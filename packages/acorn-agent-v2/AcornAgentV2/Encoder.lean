module

public import AcornContracts.Conversion
public import AcornContracts.Poly
public import AcornContracts.PortableTrig
public import AcornAgentV2.Config

public section

namespace Acorn.V2.Agent

@[expose] def splitMix64 (x : UInt64) : UInt64 :=
  let z0 := x + 0x9e3779b97f4a7c15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

@[expose] def tokenHash (word : Features.SensorWord) : UInt64 :=
  splitMix64 (word.channel ^^^ splitMix64 (word.value + 0x517cc1b727220a95))

@[expose] def tokenBucket (tokenBuckets : Nat) (hPos : 0 < tokenBuckets)
    (word : Features.SensorWord) : Fin tokenBuckets :=
  ⟨(tokenHash word).toNat % tokenBuckets, Nat.mod_lt _ hPos⟩

@[expose, inline] def tokenContribution64OfHash (h : UInt64) : Binary64 :=
  let signBit := ((h >>> 32) &&& 1) <<< 63
  let levelBits := ((h >>> 33) &&& 0xff) <<< 44
  ⟨signBit ||| 0x3fe0000000000000 ||| levelBits⟩

@[expose] def tokenContribution64 (word : Features.SensorWord) : Binary64 :=
  tokenContribution64OfHash (tokenHash word)

@[expose] def narrowTanh64 (x : Binary64) : Acorn.Poly.UnitScalar :=
  Bounded32.project Acorn.Poly.unitSigned (Conversion.narrow (PortableTrig.tanhWide64 x))

def accumTokensCosted (tokenBuckets : Nat) (hPos : 0 < tokenBuckets)
    (tokens : List Features.SensorWord) : AgentCosted (Vector Binary64 tokenBuckets) :=
  CostedWith.foldl
    (fun acc word =>
      let bucket := tokenBucket tokenBuckets hPos word
      let nextVal := (acc.get bucket).add (tokenContribution64 word)
      CostedWith.op .encodeToken (acc.set bucket.val nextVal bucket.isLt))
    (Vector.replicate tokenBuckets PortableTrig.zero64)
    tokens

def accumScalarsCosted {maxScalars : Nat} (scalarBuckets : Nat) (hPos : 0 < scalarBuckets)
    (scalars : Vector Acorn.Poly.UnitScalar maxScalars)
    (scalarMask : Vector Bool maxScalars) :
    AgentCosted (Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) := do
  let idxs ← CostedWith.finRange maxScalars
  CostedWith.foldl
    (fun acc idx =>
      CostedWith.op .encodeScalar
        (if scalarMask.get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (acc.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (acc.2.get b).add PortableTrig.one64
          (acc.1.set b.val valSum b.isLt, acc.2.set b.val maskSum b.isLt)
        else
          acc))
    (Vector.replicate scalarBuckets PortableTrig.zero64,
      Vector.replicate scalarBuckets PortableTrig.zero64)
    idxs

def finalizeObsCosted (cfg : AgentConfig)
    (tokAcc : Vector Binary64 cfg.tokenBuckets)
    (scalValAcc scalMaskAcc : Vector Binary64 cfg.scalarBuckets) :
    AgentCosted (Vector Acorn.Poly.UnitScalar cfg.obsDim) :=
  CostedWith.ofFn fun idx : Fin cfg.obsDim =>
    let raw64 :=
      if hTok : idx.val < cfg.tokenBuckets then
        tokAcc[idx.val]'hTok
      else if hVal : idx.val < cfg.tokenBuckets + cfg.scalarBuckets then
        scalValAcc[idx.val - cfg.tokenBuckets]'(by omega)
      else
        scalMaskAcc[idx.val - (cfg.tokenBuckets + cfg.scalarBuckets)]'(by
          have hLt := idx.isLt
          unfold AgentConfig.obsDim at hLt
          omega)
    CostedWith.op .encodeClose (narrowTanh64 raw64)

@[inline] def encodeObsCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (Vector Acorn.Poly.UnitScalar cfg.obsDim) := do
  let tokAcc ← accumTokensCosted cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens
  let scalAcc ← accumScalarsCosted cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask
  finalizeObsCosted cfg tokAcc scalAcc.1 scalAcc.2

def encodeObs {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    Vector Acorn.Poly.UnitScalar cfg.obsDim :=
  (encodeObsCosted cfg obs).val

@[expose] def unitScalarVecToBinary32 {n : Nat}
    (v : Vector Acorn.Poly.UnitScalar n) : Vector Binary32 n :=
  Vector.ofFn fun i => (v.get i).value

@[expose] def encodeObsWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  Library.foldl.work (κ .visit) maxTokens (κ .encodeToken) +
    ((Library.finRange.control (κ .visit) maxScalars +
        Library.foldl.work (κ .visit) maxScalars (κ .encodeScalar)) +
      Library.ofFn.work (κ .visit) cfg.obsDim (κ .encodeClose))

theorem accumTokensCosted_within (tokenBuckets : Nat) (hPos : 0 < tokenBuckets)
    {maxTokens : Nat} (tokens : List Features.SensorWord)
    (hBound : tokens.length ≤ maxTokens) (κ : CostsOf AgentSite) :
    (accumTokensCosted tokenBuckets hPos tokens).Within κ
      (Library.foldl.work (κ .visit) maxTokens (κ .encodeToken)) := by
  unfold accumTokensCosted
  have hFold := CostedWith.foldl_within (κ := κ) (bound := κ .encodeToken)
    (init := Vector.replicate tokenBuckets PortableTrig.zero64)
    (items := tokens)
    (step := fun acc word =>
      let bucket := tokenBucket tokenBuckets hPos word
      let nextVal := (acc.get bucket).add (tokenContribution64 word)
      CostedWith.op .encodeToken (acc.set bucket.val nextVal bucket.isLt))
    (fun _ _ _ => CostedWith.op_within .encodeToken _ κ)
  exact hFold.mono (Library.work_mono .foldl hBound (Nat.le_refl _))

theorem accumScalarsCosted_within {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (scalars : Vector Acorn.Poly.UnitScalar maxScalars)
    (scalarMask : Vector Bool maxScalars) (κ : CostsOf AgentSite) :
    (accumScalarsCosted scalarBuckets hPos scalars scalarMask).Within κ
      (Library.finRange.control (κ .visit) maxScalars +
        Library.foldl.work (κ .visit) maxScalars (κ .encodeScalar)) := by
  unfold accumScalarsCosted
  refine CostedWith.bind_within (CostedWith.finRange_within maxScalars κ) ?_
  rw [CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within (κ := κ) (bound := κ .encodeScalar)
    (init := (Vector.replicate scalarBuckets PortableTrig.zero64,
      Vector.replicate scalarBuckets PortableTrig.zero64))
    (items := List.finRange maxScalars)
    (step := fun acc idx =>
      CostedWith.op .encodeScalar
        (if scalarMask.get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (acc.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (acc.2.get b).add PortableTrig.one64
          (acc.1.set b.val valSum b.isLt, acc.2.set b.val maskSum b.isLt)
        else
          acc))
    (fun _ _ _ => CostedWith.op_within .encodeScalar _ κ)
  rw [List.length_finRange] at hFold
  exact hFold

theorem finalizeObsCosted_within (cfg : AgentConfig)
    (tokAcc : Vector Binary64 cfg.tokenBuckets)
    (scalValAcc scalMaskAcc : Vector Binary64 cfg.scalarBuckets) (κ : CostsOf AgentSite) :
    (finalizeObsCosted cfg tokAcc scalValAcc scalMaskAcc).Within κ
      (Library.ofFn.work (κ .visit) cfg.obsDim (κ .encodeClose)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .encodeClose _ κ

theorem encodeObsCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (κ : CostsOf AgentSite) :
    (encodeObsCosted cfg obs).Within κ (encodeObsWork cfg maxTokens maxScalars κ) := by
  unfold encodeObsCosted encodeObsWork
  refine CostedWith.bind_within_all
    (accumTokensCosted_within cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens obs.tokensBounded κ)
    fun tokAcc => ?_
  refine CostedWith.bind_within_all
    (accumScalarsCosted_within cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask κ)
    fun scalAcc => ?_
  exact finalizeObsCosted_within cfg tokAcc scalAcc.1 scalAcc.2 κ

theorem encodeObs_coord_finite {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (i : Fin cfg.obsDim) :
    ((encodeObs cfg obs).get i).value.Finite :=
  ((encodeObs cfg obs).get i).legal.1

theorem encodeObs_coord_unitSigned {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (i : Fin cfg.obsDim) :
    Acorn.Poly.unitSigned.Contains ((encodeObs cfg obs).get i).value :=
  ((encodeObs cfg obs).get i).legal

theorem encodeObs_val_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeObsCosted cfg obs).val = encodeObs cfg obs := by rfl

@[expose] def accumTokensVal (tokenBuckets : Nat) (hPos : 0 < tokenBuckets)
    (tokens : List Features.SensorWord) : Vector Binary64 tokenBuckets :=
  tokens.foldl
    (fun acc word =>
      let bucket := tokenBucket tokenBuckets hPos word
      let nextVal := (acc.get bucket).add (tokenContribution64 word)
      acc.set bucket.val nextVal bucket.isLt)
    (Vector.replicate tokenBuckets PortableTrig.zero64)

@[expose] def accumScalarsVal {maxScalars : Nat} (scalarBuckets : Nat) (hPos : 0 < scalarBuckets)
    (scalars : Vector Acorn.Poly.UnitScalar maxScalars)
    (scalarMask : Vector Bool maxScalars) :
    Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets :=
  (List.finRange maxScalars).foldl
    (fun acc idx =>
      if scalarMask.get idx = true then
        let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
        let valSum := (acc.1.get b).add (Conversion.widen (scalars.get idx).value)
        let maskSum := (acc.2.get b).add PortableTrig.one64
        (acc.1.set b.val valSum b.isLt, acc.2.set b.val maskSum b.isLt)
      else
        acc)
    (Vector.replicate scalarBuckets PortableTrig.zero64,
      Vector.replicate scalarBuckets PortableTrig.zero64)

theorem accumTokensCosted_val (tokenBuckets : Nat) (hPos : 0 < tokenBuckets)
    (tokens : List Features.SensorWord) :
    (accumTokensCosted tokenBuckets hPos tokens).val =
      accumTokensVal tokenBuckets hPos tokens := by
  simp only [accumTokensCosted, accumTokensVal, CostedWith.foldl_val, CostedWith.op_val]

theorem accumScalarsCosted_val {maxScalars : Nat} (scalarBuckets : Nat) (hPos : 0 < scalarBuckets)
    (scalars : Vector Acorn.Poly.UnitScalar maxScalars)
    (scalarMask : Vector Bool maxScalars) :
    (accumScalarsCosted scalarBuckets hPos scalars scalarMask).val =
      accumScalarsVal scalarBuckets hPos scalars scalarMask := by
  simp only [accumScalarsCosted, accumScalarsVal, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

theorem encodeObs_get_token {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (i : Fin cfg.tokenBuckets) :
    (encodeObs cfg obs).get ⟨i.val, by unfold AgentConfig.obsDim; omega⟩ =
      narrowTanh64 ((accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens).get i) := by
  have hDim : i.val < cfg.obsDim := by unfold AgentConfig.obsDim; omega
  have hEq : encodeObs cfg obs =
      Vector.ofFn (fun idx : Fin cfg.obsDim =>
        narrowTanh64
          (if hTok : idx.val < cfg.tokenBuckets then
            (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens)[idx.val]'hTok
          else if hVal : idx.val < cfg.tokenBuckets + cfg.scalarBuckets then
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).1[idx.val - cfg.tokenBuckets]'(by omega)
          else
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).2[idx.val - (cfg.tokenBuckets + cfg.scalarBuckets)]'(by
              have hLt := idx.isLt; unfold AgentConfig.obsDim at hLt; omega))) := by
    simp only [encodeObs, encodeObsCosted, finalizeObsCosted, CostedWith.bind_val,
      accumTokensCosted_val, accumScalarsCosted_val, CostedWith.ofFn_val, CostedWith.op_val]
  rw [hEq]
  change (Vector.ofFn _)[i.val]'hDim =
    narrowTanh64 ((accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens)[i.val]'i.isLt)
  rw [Vector.getElem_ofFn]
  simp only [i.isLt, ↓reduceDIte]

theorem encodeObs_get_scalarVal {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (i : Fin cfg.scalarBuckets) :
    (encodeObs cfg obs).get ⟨cfg.tokenBuckets + i.val, by unfold AgentConfig.obsDim; omega⟩ =
      narrowTanh64
        ((accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).1.get i) := by
  have hDim : cfg.tokenBuckets + i.val < cfg.obsDim := by unfold AgentConfig.obsDim; omega
  have hNotTok : ¬ (cfg.tokenBuckets + i.val < cfg.tokenBuckets) := by omega
  have hVal : cfg.tokenBuckets + i.val < cfg.tokenBuckets + cfg.scalarBuckets := by omega
  have hSub : cfg.tokenBuckets + i.val - cfg.tokenBuckets = i.val := by omega
  have hEq : encodeObs cfg obs =
      Vector.ofFn (fun idx : Fin cfg.obsDim =>
        narrowTanh64
          (if hTok : idx.val < cfg.tokenBuckets then
            (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens)[idx.val]'hTok
          else if hV : idx.val < cfg.tokenBuckets + cfg.scalarBuckets then
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).1[idx.val - cfg.tokenBuckets]'(by omega)
          else
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).2[idx.val - (cfg.tokenBuckets + cfg.scalarBuckets)]'(by
              have hLt := idx.isLt; unfold AgentConfig.obsDim at hLt; omega))) := by
    simp only [encodeObs, encodeObsCosted, finalizeObsCosted, CostedWith.bind_val,
      accumTokensCosted_val, accumScalarsCosted_val, CostedWith.ofFn_val, CostedWith.op_val]
  rw [hEq]
  change (Vector.ofFn _)[cfg.tokenBuckets + i.val]'hDim =
    narrowTanh64 ((accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).1[i.val]'i.isLt)
  rw [Vector.getElem_ofFn]
  simp only [hNotTok, hVal, ↓reduceDIte, hSub]

theorem encodeObs_get_scalarMask {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (i : Fin cfg.scalarBuckets) :
    (encodeObs cfg obs).get
        ⟨cfg.tokenBuckets + cfg.scalarBuckets + i.val, by unfold AgentConfig.obsDim; omega⟩ =
      narrowTanh64
        ((accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).2.get i) := by
  have hDim : cfg.tokenBuckets + cfg.scalarBuckets + i.val < cfg.obsDim := by
    unfold AgentConfig.obsDim; omega
  have hNotTok : ¬ (cfg.tokenBuckets + cfg.scalarBuckets + i.val < cfg.tokenBuckets) := by omega
  have hNotVal : ¬ (cfg.tokenBuckets + cfg.scalarBuckets + i.val < cfg.tokenBuckets + cfg.scalarBuckets) := by omega
  have hSub : cfg.tokenBuckets + cfg.scalarBuckets + i.val - (cfg.tokenBuckets + cfg.scalarBuckets) = i.val := by omega
  have hEq : encodeObs cfg obs =
      Vector.ofFn (fun idx : Fin cfg.obsDim =>
        narrowTanh64
          (if hTok : idx.val < cfg.tokenBuckets then
            (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens)[idx.val]'hTok
          else if hV : idx.val < cfg.tokenBuckets + cfg.scalarBuckets then
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).1[idx.val - cfg.tokenBuckets]'(by omega)
          else
            (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).2[idx.val - (cfg.tokenBuckets + cfg.scalarBuckets)]'(by
              have hLt := idx.isLt; unfold AgentConfig.obsDim at hLt; omega))) := by
    simp only [encodeObs, encodeObsCosted, finalizeObsCosted, CostedWith.bind_val,
      accumTokensCosted_val, accumScalarsCosted_val, CostedWith.ofFn_val, CostedWith.op_val]
  rw [hEq]
  change (Vector.ofFn _)[cfg.tokenBuckets + cfg.scalarBuckets + i.val]'hDim =
    narrowTanh64 ((accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask).2[i.val]'i.isLt)
  rw [Vector.getElem_ofFn]
  simp only [hNotTok, hNotVal, ↓reduceDIte, hSub]

end Acorn.V2.Agent
