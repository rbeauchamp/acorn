module

public import AcornPrimitives.R2A2CapCodec
public import AcornVerif.R2A2CapWork

public section

namespace Acorn.R2A2Cap

@[expose] def StateEquiv (w : Acorn.Wire.WireInterface) (s1 s2 : AgentState w) : Prop :=
  let c := Config.forWire w
  s1.cfg = c ∧
  s2.cfg = c ∧
  s1.rng = s2.rng ∧
  min c.maturity s1.stepCount = min c.maturity s2.stepCount ∧
  s1.gtAccrual = s2.gtAccrual ∧
  s1.sigmaR = s2.sigmaR ∧
  s1.sparse = s2.sparse ∧
  s1.head = s2.head ∧
  s1.stats.fMean = s2.stats.fMean ∧
  s1.stats.fVar = s2.stats.fVar ∧
  s1.stats.rankUtil = s2.stats.rankUtil ∧
  s1.stats.unitAge.size = c.bankSize ∧
  s2.stats.unitAge.size = c.bankSize ∧
  (∀ i : Nat, min c.maturity (s1.stats.unitAge[i]?.getD 0) = min c.maturity (s2.stats.unitAge[i]?.getD 0)) ∧
  s1.prev = s2.prev

private theorem getNat_eq_getElem?_getD (arr : Array Nat) (idx : Nat) :
    getNat arr idx = arr[idx]?.getD 0 := by
  unfold getNat
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.not_lt.mp h)]
    rfl

private theorem min_le_iff (m a b : Nat) (h : min m a = min m b) : (m ≤ a ↔ m ≤ b) := by
  omega

private theorem min_succ_eq (m a b : Nat) (h : min m a = min m b) :
    min m (a + 1) = min m (b + 1) := by
  omega

private theorem setNat_getElem?_getD (arr : Array Nat) (idx val i : Nat) :
    (setNat arr idx val)[i]?.getD 0 =
      if i = idx ∧ idx < arr.size then val else arr[i]?.getD 0 := by
  unfold setNat
  split
  · rename_i hIdx
    by_cases hEq : i = idx
    · subst hEq
      have hLt : i < (arr.set i val hIdx).size := by rw [Array.size_set]; exact hIdx
      rw [Array.getElem?_eq_getElem hLt, Array.getElem_set_self]
      simp [hIdx]
    · by_cases hLt : i < arr.size
      · have hLt' : i < (arr.set idx val hIdx).size := by rw [Array.size_set]; exact hLt
        rw [Array.getElem?_eq_getElem hLt', Array.getElem_set_ne hIdx hLt (Ne.symm hEq),
          Array.getElem?_eq_getElem hLt]
        simp [hEq]
      · have hGe' : (arr.set idx val hIdx).size ≤ i := by rw [Array.size_set]; omega
        rw [Array.getElem?_eq_none hGe', Array.getElem?_eq_none (by omega)]
        simp [hEq]
  · rename_i hNot
    simp [hNot]

private theorem foldNatRec_congr {α : Type} (n i : Nat) (a1 a2 : α)
    (f1 f2 : α → Nat → α) (hA : a1 = a2) (hF : ∀ a k, f1 a k = f2 a k) :
    foldNatRec n i a1 f1 = foldNatRec n i a2 f2 := by
  induction n generalizing i a1 a2 with
  | zero => exact hA
  | succ rem ih =>
    unfold foldNatRec
    exact ih (i + 1) (f1 a1 i) (f2 a2 i) (by rw [hA, hF])

private theorem findGtVictim_stateEquiv {w : Acorn.Wire.WireInterface}
    (s1 s2 : AgentState w) (accrualReady : Bool) (hEq : StateEquiv w s1 s2) :
    (findGtVictimCosted defaultR2A2CapOps s1 accrualReady).val =
      (findGtVictimCosted defaultR2A2CapOps s2 accrualReady).val := by
  rcases hEq with ⟨hC1, hC2, _, _, _, _, _, hHead, _, _, hRu, _, _, hAge, _⟩
  unfold findGtVictimCosted
  simp only [costedBind_val, CostedWith.op_val, CostedWith.arrayToList_val]
  have hMeanEq :
      (foldNatCosted s1.cfg.bankSize (Array.mkEmpty s1.cfg.bankSize) fun acc u =>
        CostedWith.bind
          (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
            CostedWith.op .gtVictim
              (admitOp defaultR2A2CapOps (s.add (stepSizeOp defaultR2A2CapOps
                (getB32 s1.head.betaNl (a * s1.cfg.bankSize + u))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (acc.push (admitOp defaultR2A2CapOps (sumA.div
                (Binary32.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64))))).val =
      (foldNatCosted s2.cfg.bankSize (Array.mkEmpty s2.cfg.bankSize) fun acc u =>
        CostedWith.bind
          (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
            CostedWith.op .gtVictim
              (admitOp defaultR2A2CapOps (s.add (stepSizeOp defaultR2A2CapOps
                (getB32 s2.head.betaNl (a * s2.cfg.bankSize + u))))))
          fun sumA =>
            CostedWith.op .gtVictim
              (acc.push (admitOp defaultR2A2CapOps (sumA.div
                (Binary32.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64))))).val := by
    rw [hC1, hC2, hHead]
  congr 1
  rw [hMeanEq, hC1, hC2, hRu]
  generalize (foldNatCosted (Config.forWire w).bankSize (Array.mkEmpty (Config.forWire w).bankSize)
    fun acc u =>
      CostedWith.bind
        (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
          CostedWith.op .gtVictim
            (admitOp defaultR2A2CapOps (s.add (stepSizeOp defaultR2A2CapOps
              (getB32 s2.head.betaNl (a * (Config.forWire w).bankSize + u))))))
        fun sumA =>
          CostedWith.op .gtVictim
            (acc.push (admitOp defaultR2A2CapOps (sumA.div
              (Binary32.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64))))).val = meanAlphas
  rw [foldNatCosted_val, foldNatCosted_val]
  unfold foldNat
  refine foldNatRec_congr _ 0 none none _ _ rfl fun best? u => ?_
  simp only [CostedWith.op_val]
  have hElig :
      gtEligibleOp defaultR2A2CapOps (Config.forWire w)
        { age := getNat s1.stats.unitAge u
          meanAlpha := getB32 meanAlphas u
          medAlpha := (median32Costed defaultR2A2CapOps meanAlphas.toList).val
          rankUtil := getB32 s2.stats.rankUtil u
          medUtil := (median32Costed defaultR2A2CapOps s2.stats.rankUtil.toList).val
          accrualReady := accrualReady } =
      gtEligibleOp defaultR2A2CapOps (Config.forWire w)
        { age := getNat s2.stats.unitAge u
          meanAlpha := getB32 meanAlphas u
          medAlpha := (median32Costed defaultR2A2CapOps meanAlphas.toList).val
          rankUtil := getB32 s2.stats.rankUtil u
          medUtil := (median32Costed defaultR2A2CapOps s2.stats.rankUtil.toList).val
          accrualReady := accrualReady } := by
    unfold gtEligibleOp defaultR2A2CapOps gtEligible32
    dsimp only
    rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]
    have hDec : decide ((Config.forWire w).maturity ≤ s1.stats.unitAge[u]?.getD 0) =
        decide ((Config.forWire w).maturity ≤ s2.stats.unitAge[u]?.getD 0) :=
      decide_eq_decide.mpr (min_le_iff _ _ _ (hAge u))
    rw [hDec]
  rw [hElig]

private theorem updateUtilities_stateEquiv {w : Acorn.Wire.WireInterface}
    (s1 s2 : AgentState w) (feats : Array Binary32) (hEq : StateEquiv w s1 s2) :
    StateEquiv w (updateUtilities defaultR2A2CapOps s1 feats)
      (updateUtilities defaultR2A2CapOps s2 feats) := by
  rcases hEq with
    ⟨hC1, hC2, hRng, hStep, hAcc, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2, hAge, hPrev⟩
  unfold updateUtilities updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [foldNatCosted_val, foldNatCosted_val]
  unfold foldNat
  have hRec : ∀ n i
      (a1 a2 : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat),
      a1.1 = a2.1 → a1.2.1 = a2.2.1 → a1.2.2.1 = a2.2.2.1 →
      a1.2.2.2.size = (Config.forWire w).bankSize →
      a2.2.2.2.size = (Config.forWire w).bankSize →
      (∀ k : Nat, min (Config.forWire w).maturity (a1.2.2.2[k]?.getD 0) =
        min (Config.forWire w).maturity (a2.2.2.2[k]?.getD 0)) →
      let r1 := foldNatRec n i a1 (fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitOp defaultR2A2CapOps (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
        let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
        let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegOp defaultR2A2CapOps
          (((Config.forWire w).utilDecay.mul oldV).add
            ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
        let ws := (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
          CostedWith.op .utilUpdate
            (admitOp defaultR2A2CapOps
              (s.add (abs32 (getB32 s2.head.wNl (a * (Config.forWire w).bankSize + u)))))).val
        let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
        let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 ruArr u)).add
          ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
        (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
          setNat ageArr u (getNat ageArr u + 1)))
      let r2 := foldNatRec n i a2 (fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitOp defaultR2A2CapOps (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
        let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
        let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegOp defaultR2A2CapOps
          (((Config.forWire w).utilDecay.mul oldV).add
            ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
        let ws := (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
          CostedWith.op .utilUpdate
            (admitOp defaultR2A2CapOps
              (s.add (abs32 (getB32 s2.head.wNl (a * (Config.forWire w).bankSize + u)))))).val
        let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
        let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 ruArr u)).add
          ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
        (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
          setNat ageArr u (getNat ageArr u + 1)))
      r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2.1 = r2.2.2.1 ∧
      r1.2.2.2.size = (Config.forWire w).bankSize ∧
      r2.2.2.2.size = (Config.forWire w).bankSize ∧
      (∀ k : Nat, min (Config.forWire w).maturity (r1.2.2.2[k]?.getD 0) =
        min (Config.forWire w).maturity (r2.2.2.2[k]?.getD 0)) := by
    intro n
    induction n with
    | zero =>
      intro i a1 a2 h1 h2 h3 hs1 hs2 ha
      exact ⟨h1, h2, h3, hs1, hs2, ha⟩
    | succ rem ih =>
      intro i a1 a2 h1 h2 h3 hs1 hs2 ha
      rcases a1 with ⟨fm1, fv1, ru1, age1⟩
      rcases a2 with ⟨fm2, fv2, ru2, age2⟩
      dsimp only at h1 h2 h3 hs1 hs2 ha
      subst h1; subst h2; subst h3
      unfold foldNatRec
      refine ih (i + 1) _ _ rfl rfl rfl ?_ ?_ ?_
      · exact (setNat_size _ _ _).trans hs1
      · exact (setNat_size _ _ _).trans hs2
      · intro k
        rw [setNat_getElem?_getD, setNat_getElem?_getD, hs1, hs2]
        split
        · rw [getNat_eq_getElem?_getD, getNat_eq_getElem?_getD]
          exact min_succ_eq _ _ _ (ha i)
        · exact ha k
  have hMain := hRec (Config.forWire w).bankSize 0
    (s1.stats.fMean, s1.stats.fVar, s1.stats.rankUtil, s1.stats.unitAge)
    (s2.stats.fMean, s2.stats.fVar, s2.stats.rankUtil, s2.stats.unitAge)
    hFM hFV hRu hSz1 hSz2 hAge
  have hStepFnEq :
      (fun (a : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) (u : Nat) =>
        (let fu := admitOp defaultR2A2CapOps (getB32 feats u)
         let oldM := getB32 a.1 u
         let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
         let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
         let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
         let oldV := getB32 a.2.1 u
         let newV := clampNonnegOp defaultR2A2CapOps
           (((Config.forWire w).utilDecay.mul oldV).add
             ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
         let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
         CostedWith.bind
           (foldNatCosted w.iface.maxActions.word.toNat Binary32.zero fun s a_1 =>
             CostedWith.op .utilUpdate
               (admitOp defaultR2A2CapOps
                 (s.add (abs32 (getB32 s2.head.wNl (a_1 * (Config.forWire w).bankSize + u))))))
           fun ws =>
             let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
             let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 a.2.2.1 u)).add
               ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
             CostedWith.op .utilUpdate
               (setB32 a.1 u newM, setB32 a.2.1 u newV, setB32 a.2.2.1 u newRu,
                 setNat a.2.2.2 u (getNat a.2.2.2 u + 1))).val) =
      (fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitOp defaultR2A2CapOps (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
        let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
        let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegOp defaultR2A2CapOps
          (((Config.forWire w).utilDecay.mul oldV).add
            ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
        let ws := (foldNatCosted w.iface.maxActions.word.toNat Binary32.zero fun s a =>
          CostedWith.op .utilUpdate
            (admitOp defaultR2A2CapOps
              (s.add (abs32 (getB32 s2.head.wNl (a * (Config.forWire w).bankSize + u)))))).val
        let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
        let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 ruArr u)).add
          ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
        (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
          setNat ageArr u (getNat ageArr u + 1))) := by
    funext a u
    rcases a with ⟨fmArr, fvArr, ruArr, ageArr⟩
    simp only [costedBind_val, CostedWith.op_val]
  unfold StateEquiv
  dsimp only
  rw [hC1, hC2, hHead]
  have hLhsEq :
      (fun x u =>
        (match x with
         | (fmArr, fvArr, ruArr, ageArr) =>
           let fu := admitOp defaultR2A2CapOps (getB32 feats u)
           let oldM := getB32 fmArr u
           let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
           let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
           let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
           let oldV := getB32 fvArr u
           let newV := clampNonnegOp defaultR2A2CapOps
             (((Config.forWire w).utilDecay.mul oldV).add
               ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
           let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
           CostedWith.bind
             (foldNatCosted w.iface.maxActions.word.toNat Binary32.zero fun s a =>
               CostedWith.op .utilUpdate
                 (admitOp defaultR2A2CapOps
                   (s.add (abs32 (getB32 s2.head.wNl (a * (Config.forWire w).bankSize + u))))))
             fun ws =>
               let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
               let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 ruArr u)).add
                 ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
               CostedWith.op .utilUpdate
                 (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
                   setNat ageArr u (getNat ageArr u + 1))).val) =
      (fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitOp defaultR2A2CapOps (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitOp defaultR2A2CapOps (fu.sub oldM)
        let newM := admitOp defaultR2A2CapOps (oldM.add ((Config.forWire w).oneMinusUtilDecay.mul diff))
        let diff2 := admitOp defaultR2A2CapOps (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegOp defaultR2A2CapOps
          (((Config.forWire w).utilDecay.mul oldV).add
            ((Config.forWire w).oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitOp defaultR2A2CapOps (Portable.sqrt newV)
        let ws := (foldNatCosted w.iface.maxActions.word.toNat Binary32.zero fun s a =>
          CostedWith.op .utilUpdate
            (admitOp defaultR2A2CapOps
              (s.add (abs32 (getB32 s2.head.wNl (a * (Config.forWire w).bankSize + u)))))).val
        let instUtil := perturbationUtilOp defaultR2A2CapOps sigma ws
        let newRu := admitOp defaultR2A2CapOps (((Config.forWire w).utilDecay.mul (getB32 ruArr u)).add
          ((Config.forWire w).oneMinusUtilDecay.mul instUtil))
        (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
          setNat ageArr u (getNat ageArr u + 1))) := by
    funext x u
    rcases x with ⟨fmArr, fvArr, ruArr, ageArr⟩
    simp only [costedBind_val, CostedWith.op_val]
  have _ := hStepFnEq
  rw [hLhsEq]
  exact ⟨rfl, rfl, hRng, hStep, hAcc, hSig, hSp, rfl, hMain.1, hMain.2.1, hMain.2.2.1,
    hMain.2.2.2.1, hMain.2.2.2.2.1, hMain.2.2.2.2.2, hPrev⟩

private theorem applyGtReplacement_stateEquiv {w : Acorn.Wire.WireInterface}
    (s1 s2 : AgentState w) (hEq : StateEquiv w s1 s2) :
    let r1 := applyGtReplacement defaultR2A2CapOps s1
    let r2 := applyGtReplacement defaultR2A2CapOps s2
    r1.2 = r2.2 ∧ StateEquiv w r1.1 r2.1 := by
  have hEq0 := hEq
  rcases hEq with
    ⟨hC1, hC2, hRng, hStep, hAcc, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2, hAge, hPrev⟩
  have hMat : (s1.cfg.maturity ≤ s1.stepCount) ↔ (s2.cfg.maturity ≤ s2.stepCount) := by
    rw [hC1, hC2]
    exact min_le_iff _ _ _ hStep
  have hGtA :
      (if s1.cfg.maturity ≤ s1.stepCount then
        ((admitOp defaultR2A2CapOps s1.gtAccrual).add
          (admitOp defaultR2A2CapOps
            (s1.cfg.replaceRate.mul (Binary32.ofUInt64 s1.cfg.bankSize.toUInt64)))).saturate
          .zero Binary32.one
      else admitOp defaultR2A2CapOps s1.gtAccrual) =
      (if s2.cfg.maturity ≤ s2.stepCount then
        ((admitOp defaultR2A2CapOps s2.gtAccrual).add
          (admitOp defaultR2A2CapOps
            (s2.cfg.replaceRate.mul (Binary32.ofUInt64 s2.cfg.bankSize.toUInt64)))).saturate
          .zero Binary32.one
      else admitOp defaultR2A2CapOps s2.gtAccrual) := by
    by_cases h1 : s1.cfg.maturity ≤ s1.stepCount
    · have h2 := hMat.mp h1
      simp only [h1, h2, ↓reduceIte]
      rw [hC1, hC2, hAcc]
    · have h2 : ¬ s2.cfg.maturity ≤ s2.stepCount := fun hm => h1 (hMat.mpr hm)
      simp only [h1, h2, ↓reduceIte]
      rw [hAcc]
  have hVic := findGtVictim_stateEquiv s1 s2 true hEq0
  unfold applyGtReplacement applyGtReplacementCosted
  simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val]
  rw [hGtA]
  generalize (if s2.cfg.maturity ≤ s2.stepCount then
      ((admitOp defaultR2A2CapOps s2.gtAccrual).add
        (admitOp defaultR2A2CapOps
          (s2.cfg.replaceRate.mul (Binary32.ofUInt64 s2.cfg.bankSize.toUInt64)))).saturate
        .zero Binary32.one
    else admitOp defaultR2A2CapOps s2.gtAccrual) = gtA
  cases h1 : gtA.less Binary32.one with
  | true =>
    simp only [↓reduceIte]
    exact ⟨trivial, hC1, hC2, hRng, hStep, rfl, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2,
      hAge, hPrev⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hVic]
    cases (findGtVictimCosted defaultR2A2CapOps s2 true).val with
    | none =>
      simp only [CostedWith.op_val]
      exact ⟨trivial, hC1, hC2, hRng, hStep, rfl, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2,
        hAge, hPrev⟩
    | some u =>
      simp only [costedBind_val, CostedWith.op_val]
      refine ⟨trivial, hC1, hC2, ?_, hStep, rfl, hSig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPrev⟩
      · rw [hC1, hC2, hSp, hRng]
      · rw [hC1, hC2, hSp, hRng]
      · rw [hC1, hC2, hFM, hHead]
      · unfold resetGtStats; dsimp only; rw [hFM]
      · unfold resetGtStats; dsimp only; rw [hFV]
      · unfold resetGtStats; dsimp only; rw [hRu]
      · unfold resetGtStats; exact (setNat_size _ _ _).trans hSz1
      · unfold resetGtStats; exact (setNat_size _ _ _).trans hSz2
      · intro i
        unfold resetGtStats
        dsimp only
        rw [setNat_getElem?_getD, setNat_getElem?_getD, hSz1, hSz2]
        split
        · rfl
        · exact hAge i

private theorem stepCore_eq_parts (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (rew : Binary32) :
    let obs := (encodeObsCosted ops state.cfg rawObs).val
    let fwd := (forwardBankCosted ops state obs).val
    let qVals := (evalQValuesCosted ops state obs fwd.1).val
    let sel := (selectActionRawCosted ops state.cfg qVals available state.rng).val
    let act := if available.allowed[sel.1] = true then sel.1 else available.firstLegal
    (stepCoreCosted ops w state rawObs available rew).val =
      stepCoreUpdate ops w state obs fwd.1 fwd.2.1 fwd.2.2 act (getB32 qVals act.val) sel.2 rew := by
  unfold stepCoreCosted stepCoreUpdate
  simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]

private theorem stepCoreUpdate_fst (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (obs feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32) :
    (stepCoreUpdate ops w state obs feats pPre qPre act qAct rng1 rew).1 = act := by
  unfold stepCoreUpdate stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]

private theorem r2a2CapStep_of_core_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (res : Fin w.iface.maxActions.word.toNat × AgentState w)
    (act : Fin w.iface.maxActions.word.toNat)
    (hCore : (stepCoreCosted defaultR2A2CapOps w state percept.obs percept.available
      (admitOp defaultR2A2CapOps percept.reward)).val = res)
    (hFst : res.1 = act) (hAllowed : percept.available.allowed[act] = true) :
    r2a2CapStep w state percept = (act, { res.2 with cfg := state.cfg }) := by
  rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
  dsimp only
  have h1 : (stepCoreCosted defaultR2A2CapOps w state percept.obs percept.available
      (admitOp defaultR2A2CapOps percept.reward)).val.1 = act :=
    (congrArg Prod.fst hCore).trans hFst
  have h2 : (stepCoreCosted defaultR2A2CapOps w state percept.obs percept.available
      (admitOp defaultR2A2CapOps percept.reward)).val.2 = res.2 :=
    congrArg Prod.snd hCore
  refine Prod.ext ?_ ?_
  · split
    · exact h1
    · rename_i hNot
      exfalso
      apply hNot
      have hGet : ∀ a b : Fin w.iface.maxActions.word.toNat, a = b →
          percept.available.allowed[a] = percept.available.allowed[b] := by
        intro a b hab; subst hab; rfl
      rw [hGet _ _ h1]
      exact hAllowed
  · rw [h2]

private theorem stepCoreUpdate_respects_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (obs feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32) (hEq : StateEquiv w s1 s2) :
    StateEquiv w
      { (stepCoreUpdate defaultR2A2CapOps w s1 obs feats pPre qPre act qAct rng1 rew).2 with cfg := s1.cfg }
      { (stepCoreUpdate defaultR2A2CapOps w s2 obs feats pPre qPre act qAct rng1 rew).2 with cfg := s2.cfg } := by
  rcases hEq with
    ⟨hC1, hC2, hRng, hStep, hAcc, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2, hAge, hPrev⟩
  unfold stepCoreUpdate stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  let st2_1 := (match ({ s1 with rng := rng1 } : AgentState w).prev with
    | none => CostedWith.pure (σ := R2A2CapSite) { s1 with rng := rng1 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp (applyRewNorm defaultR2A2CapOps s1.cfg s1.sigmaR rew))
        fun rn =>
          learnFromPrevCosted defaultR2A2CapOps
            { s1 with rng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
  let st2_2 := (match ({ s2 with rng := rng1 } : AgentState w).prev with
    | none => CostedWith.pure (σ := R2A2CapSite) { s2 with rng := rng1 }
    | some pr =>
      CostedWith.bind
        (CostedWith.op .scalarOp (applyRewNorm defaultR2A2CapOps s2.cfg s2.sigmaR rew))
        fun rn =>
          learnFromPrevCosted defaultR2A2CapOps
            { s2 with rng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
  have hSt2 : StateEquiv w st2_1 st2_2 := by
    change StateEquiv w
      (match s1.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) { s1 with rng := rng1 }
       | some pr =>
         CostedWith.bind
           (CostedWith.op .scalarOp (applyRewNorm defaultR2A2CapOps s1.cfg s1.sigmaR rew))
           fun rn =>
             learnFromPrevCosted defaultR2A2CapOps
               { s1 with rng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
      (match s2.prev with
       | none => CostedWith.pure (σ := R2A2CapSite) { s2 with rng := rng1 }
       | some pr =>
         CostedWith.bind
           (CostedWith.op .scalarOp (applyRewNorm defaultR2A2CapOps s2.cfg s2.sigmaR rew))
           fun rn =>
             learnFromPrevCosted defaultR2A2CapOps
               { s2 with rng := rng1, sigmaR := rn.1 } pr rn.2 qAct).val
    rw [hPrev]
    cases hP : s2.prev with
    | none =>
      simp only [CostedWith.pure_val]
      exact ⟨hC1, hC2, rfl, hStep, hAcc, hSig, hSp, hHead, hFM, hFV, hRu, hSz1, hSz2, hAge,
        hP.symm ▸ rfl⟩
    | some pr =>
      simp only [costedBind_val, CostedWith.op_val]
      have hRnEq : applyRewNorm defaultR2A2CapOps s1.cfg s1.sigmaR rew =
          applyRewNorm defaultR2A2CapOps s2.cfg s2.sigmaR rew := by
        rw [hC1, hC2, hSig]
      let rn := applyRewNorm defaultR2A2CapOps s2.cfg s2.sigmaR rew
      rw [hRnEq]
      let x1 : AgentState w :=
        AgentState.mk s1.cfg rng1 s1.stepCount s1.gtAccrual rn.1
          s1.sparse s1.head s1.stats (some pr)
      let x2 : AgentState w :=
        AgentState.mk s2.cfg rng1 s2.stepCount s2.gtAccrual rn.1
          s2.sparse s2.head s2.stats (some pr)
      have hLSp :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.sparse =
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.sparse := by
        unfold learnFromPrevCosted
        simp only [costedBind_val, CostedWith.op_val, x1, x2]
        rw [hC1, hC2, hSp, hHead]
      have hLHd :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.head =
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.head := by
        unfold learnFromPrevCosted updateReadoutWeightsCosted updateHeadBetasCosted
        simp only [costedBind_val, CostedWith.op_val, x1, x2]
        rw [hC1, hC2, hHead]
      have hLCfg1 : (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.cfg =
          Config.forWire w := (learnFromPrev_cfg defaultR2A2CapOps x1 pr rn.2 qAct).trans hC1
      have hLCfg2 : (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.cfg =
          Config.forWire w := (learnFromPrev_cfg defaultR2A2CapOps x2 pr rn.2 qAct).trans hC2
      have hLRng1 : (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.rng = rng1 := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLRng2 : (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.rng = rng1 := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      have hLSt1 :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.stepCount = s1.stepCount := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLSt2 :
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.stepCount = s2.stepCount := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      have hLAcc1 :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.gtAccrual = s1.gtAccrual := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLAcc2 :
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.gtAccrual = s2.gtAccrual := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      have hLSig1 : (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.sigmaR = rn.1 := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLSig2 : (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.sigmaR = rn.1 := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      have hLStat1 :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.stats = s1.stats := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLStat2 :
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.stats = s2.stats := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      have hLPrev1 :
          (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val.prev = some pr := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x1]
      have hLPrev2 :
          (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val.prev = some pr := by
        unfold learnFromPrevCosted; simp only [costedBind_val, CostedWith.op_val, x2]
      change StateEquiv w
        (learnFromPrevCosted defaultR2A2CapOps x1 pr rn.2 qAct).val
        (learnFromPrevCosted defaultR2A2CapOps x2 pr rn.2 qAct).val
      refine ⟨hLCfg1, hLCfg2, hLRng1.trans hLRng2.symm, ?_, ?_, hLSig1.trans hLSig2.symm,
        hLSp, hLHd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hLSt1, hLSt2]; exact hStep
      · rw [hLAcc1, hLAcc2]; exact hAcc
      · rw [hLStat1, hLStat2]; exact hFM
      · rw [hLStat1, hLStat2]; exact hFV
      · rw [hLStat1, hLStat2]; exact hRu
      · rw [hLStat1]; exact hSz1
      · rw [hLStat2]; exact hSz2
      · rw [hLStat1, hLStat2]; exact hAge
      · rw [hLPrev1, hLPrev2]
  have hSt3 := updateUtilities_stateEquiv st2_1 st2_2 feats hSt2
  let st3_1 := updateUtilities defaultR2A2CapOps st2_1 feats
  let st3_2 := updateUtilities defaultR2A2CapOps st2_2 feats
  have hSt3Inc : StateEquiv w
      { st3_1 with stepCount := st3_1.stepCount + 1 }
      { st3_2 with stepCount := st3_2.stepCount + 1 } := by
    rcases hSt3 with ⟨a1, a2, a3, a4, a5, a5s, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
    exact ⟨a1, a2, a3, min_succ_eq _ _ _ a4, a5, a5s, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  have hSt4 := applyGtReplacement_stateEquiv _ _ hSt3Inc
  rcases hSt4 with ⟨hRepEq, hS4⟩
  rcases hS4 with ⟨_, _, b3, b4, b5, b5s, b6, b7, b8, b9, b10, b11, b12, b13, _⟩
  refine ⟨hC1, hC2, b3, b4, b5, b5s, b6, b7, b8, b9, b10, b11, b12, b13, ?_⟩
  have hWrap : ∀ r1 r2 : Option Nat, r1 = r2 →
      (let p1 := match r1 with
        | none => (feats, pPre, qPre)
        | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
       let p2 := match r2 with
        | none => (feats, pPre, qPre)
        | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
       some (PrevRecord.mk obs p1.1 p1.2.1 p1.2.2 act qAct) =
         some (PrevRecord.mk obs p2.1 p2.2.1 p2.2.2 act qAct)) := by
    intro _ _ hr; subst hr; rfl
  exact hWrap _ _ hRepEq

private theorem r2a2CapStep_eq_of_parts (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (obs : Array Binary32) (fwd : Array Binary32 × Array Binary32 × Array Binary32)
    (qVals : Array Binary32) (sel : Fin w.iface.maxActions.word.toNat × Acorn.Rng.Xoshiro256)
    (hObs : (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val = obs)
    (hFwd : (forwardBankCosted defaultR2A2CapOps state obs).val = fwd)
    (hQ : (evalQValuesCosted defaultR2A2CapOps state obs fwd.1).val = qVals)
    (hSel : (selectActionRawCosted defaultR2A2CapOps state.cfg qVals percept.available state.rng).val = sel) :
    let act := if percept.available.allowed[sel.1] = true then sel.1 else percept.available.firstLegal
    let qAct := getB32 qVals act.val
    let rew := admitOp defaultR2A2CapOps percept.reward
    let res := stepCoreUpdate defaultR2A2CapOps w state obs fwd.1 fwd.2.1 fwd.2.2 act qAct sel.2 rew
    r2a2CapStep w state percept = (act, { res.2 with cfg := state.cfg }) := by
  subst hObs
  subst hFwd
  subst hQ
  subst hSel
  have hSC := stepCore_eq_parts defaultR2A2CapOps w state percept.obs percept.available
    (admitOp defaultR2A2CapOps percept.reward)
  have hAllowed : percept.available.allowed[
      if percept.available.allowed[(selectActionRawCosted defaultR2A2CapOps state.cfg
        (evalQValuesCosted defaultR2A2CapOps state
          (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
          (forwardBankCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
        percept.available state.rng).val.1] = true then
        (selectActionRawCosted defaultR2A2CapOps state.cfg
          (evalQValuesCosted defaultR2A2CapOps state
            (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val
            (forwardBankCosted defaultR2A2CapOps state
              (encodeObsCosted defaultR2A2CapOps state.cfg percept.obs).val).val.1).val
          percept.available state.rng).val.1
      else percept.available.firstLegal] = true := by
    split
    · assumption
    · exact percept.available.firstLegal_allowed
  exact r2a2CapStep_of_core_eq w state percept _ _ hSC
    (stepCoreUpdate_fst defaultR2A2CapOps w state _ _ _ _ _ _ _ _) hAllowed

theorem r2a2CapStep_respects_stateEquiv (w : Acorn.Wire.WireInterface) (s1 s2 : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) (hEq : StateEquiv w s1 s2) :
    (r2a2CapStep w s1 percept).1 = (r2a2CapStep w s2 percept).1 ∧
    StateEquiv w (r2a2CapStep w s1 percept).2 (r2a2CapStep w s2 percept).2 := by
  have hCfg : s1.cfg = s2.cfg := hEq.1.trans hEq.2.1.symm
  have hRng : s1.rng = s2.rng := hEq.2.2.1
  have hSp : s1.sparse = s2.sparse := hEq.2.2.2.2.2.2.1
  have hHead : s1.head = s2.head := hEq.2.2.2.2.2.2.2.1
  let obs := (encodeObsCosted defaultR2A2CapOps s2.cfg percept.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps s2 obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps s2 obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps s2.cfg qVals percept.available s2.rng).val
  have hObs : (encodeObsCosted defaultR2A2CapOps s1.cfg percept.obs).val = obs := by
    dsimp only [obs]; rw [hCfg]
  have hFwd : (forwardBankCosted defaultR2A2CapOps s1 obs).val = fwd := by
    dsimp only [fwd]; unfold forwardBankCosted; dsimp only; rw [hCfg, hSp]
  have hQ : (evalQValuesCosted defaultR2A2CapOps s1 obs fwd.1).val = qVals := by
    dsimp only [qVals]; unfold evalQValuesCosted; dsimp only; rw [hCfg, hHead]
  have hSel : (selectActionRawCosted defaultR2A2CapOps s1.cfg qVals percept.available s1.rng).val = sel := by
    dsimp only [sel]; rw [hCfg, hRng]
  have hU1 := r2a2CapStep_eq_of_parts w s1 percept obs fwd qVals sel hObs hFwd hQ hSel
  have hU2 := r2a2CapStep_eq_of_parts w s2 percept obs fwd qVals sel rfl rfl rfl rfl
  rw [hU1, hU2]
  exact ⟨rfl, stepCoreUpdate_respects_stateEquiv w s1 s2 obs fwd.1 fwd.2.1 fwd.2.2 _ _ sel.2 _ hEq⟩

private theorem stepCoreUpdate_prev_eq (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (obs feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hF : feats.size = s2.cfg.bankSize) (hP : pPre.size = s2.cfg.bankSize)
    (hQ : qPre.size = s2.cfg.bankSize) :
    let st1 := (stepCoreUpdate defaultR2A2CapOps w s1 obs feats pPre qPre act qAct rng1 rew).2
    let st2 := (stepCoreUpdate defaultR2A2CapOps w s2 obs feats pPre qPre act qAct rng1 rew).2
    ∃ pr1 pr2, st1.prev = some pr1 ∧ st2.prev = some pr2 ∧
      pr1.obs = pr2.obs ∧ pr1.action = pr2.action ∧ pr1.qVal = pr2.qVal ∧
      (∀ u : Nat,
        (pr1.feats[u]? = pr2.feats[u]? ∧ pr1.pPre[u]? = pr2.pPre[u]? ∧
          pr1.qPre[u]? = pr2.qPre[u]?) ∨
        (pr1.feats[u]? = some .zero ∧ pr1.pPre[u]? = some .zero ∧
          pr1.qPre[u]? = some .zero) ∨
        (pr2.feats[u]? = some .zero ∧ pr2.pPre[u]? = some .zero ∧
          pr2.qPre[u]? = some .zero)) := by
  unfold stepCoreUpdate stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun u => ?_⟩
  have hSetNe : ∀ (arr : Array Binary32) (k : Nat), u ≠ k → (setB32 arr k .zero)[u]? = arr[u]? := by
    intro arr k hNe
    unfold setB32
    split
    · rename_i hIdx
      by_cases hLt : u < arr.size
      · have hLt' : u < (arr.set k .zero hIdx).size := by rw [Array.size_set]; exact hLt
        rw [Array.getElem?_eq_getElem hLt', Array.getElem_set_ne hIdx hLt (Ne.symm hNe),
          Array.getElem?_eq_getElem hLt]
      · rw [Array.getElem?_eq_none (by rw [Array.size_set]; omega), Array.getElem?_eq_none (by omega)]
    · rfl
  have hSetSelf : ∀ (arr : Array Binary32), u < arr.size → (setB32 arr u .zero)[u]? = some .zero := by
    intro arr hLt
    unfold setB32
    simp only [hLt, ↓reduceDIte, Array.getElem?_set_self]
  have hSetNone : ∀ (arr : Array Binary32) (k : Nat), ¬ u < arr.size → (setB32 arr k .zero)[u]? = none := by
    intro arr k hGe
    exact Array.getElem?_eq_none (by rw [setB32_size]; omega)
  cases (applyGtReplacementCosted defaultR2A2CapOps _).val.2 with
  | none =>
    cases (applyGtReplacementCosted defaultR2A2CapOps _).val.2 with
    | none => exact Or.inl ⟨rfl, rfl, rfl⟩
    | some k2 =>
      by_cases hEq2 : u = k2
      · subst hEq2
        by_cases hLt : u < s2.cfg.bankSize
        · exact Or.inr (Or.inr ⟨hSetSelf _ (hF ▸ hLt), hSetSelf _ (hP ▸ hLt), hSetSelf _ (hQ ▸ hLt)⟩)
        · exact Or.inl ⟨(Array.getElem?_eq_none (by rw [hF]; omega)).trans (hSetNone _ u (by rw [hF]; exact hLt)).symm,
            (Array.getElem?_eq_none (by rw [hP]; omega)).trans (hSetNone _ u (by rw [hP]; exact hLt)).symm,
            (Array.getElem?_eq_none (by rw [hQ]; omega)).trans (hSetNone _ u (by rw [hQ]; exact hLt)).symm⟩
      · exact Or.inl ⟨(hSetNe _ k2 hEq2).symm, (hSetNe _ k2 hEq2).symm, (hSetNe _ k2 hEq2).symm⟩
  | some k1 =>
    by_cases hEq1 : u = k1
    · subst hEq1
      by_cases hLt : u < s2.cfg.bankSize
      · exact Or.inr (Or.inl ⟨hSetSelf _ (hF ▸ hLt), hSetSelf _ (hP ▸ hLt), hSetSelf _ (hQ ▸ hLt)⟩)
      · cases (applyGtReplacementCosted defaultR2A2CapOps _).val.2 with
        | none =>
          exact Or.inl ⟨(hSetNone _ u (by rw [hF]; exact hLt)).trans (Array.getElem?_eq_none (by rw [hF]; omega)).symm,
            (hSetNone _ u (by rw [hP]; exact hLt)).trans (Array.getElem?_eq_none (by rw [hP]; omega)).symm,
            (hSetNone _ u (by rw [hQ]; exact hLt)).trans (Array.getElem?_eq_none (by rw [hQ]; omega)).symm⟩
        | some k2 =>
          exact Or.inl ⟨(hSetNone _ u (by rw [hF]; exact hLt)).trans (hSetNone _ k2 (by rw [hF]; exact hLt)).symm,
            (hSetNone _ u (by rw [hP]; exact hLt)).trans (hSetNone _ k2 (by rw [hP]; exact hLt)).symm,
            (hSetNone _ u (by rw [hQ]; exact hLt)).trans (hSetNone _ k2 (by rw [hQ]; exact hLt)).symm⟩
    · cases (applyGtReplacementCosted defaultR2A2CapOps _).val.2 with
      | none => exact Or.inl ⟨hSetNe _ k1 hEq1, hSetNe _ k1 hEq1, hSetNe _ k1 hEq1⟩
      | some k2 =>
        by_cases hEq2 : u = k2
        · subst hEq2
          by_cases hLt : u < s2.cfg.bankSize
          · exact Or.inr (Or.inr ⟨hSetSelf _ (hF ▸ hLt), hSetSelf _ (hP ▸ hLt), hSetSelf _ (hQ ▸ hLt)⟩)
          · exact Or.inl ⟨(hSetNone _ k1 (by rw [hF]; exact hLt)).trans (hSetNone _ u (by rw [hF]; exact hLt)).symm,
              (hSetNone _ k1 (by rw [hP]; exact hLt)).trans (hSetNone _ u (by rw [hP]; exact hLt)).symm,
              (hSetNone _ k1 (by rw [hQ]; exact hLt)).trans (hSetNone _ u (by rw [hQ]; exact hLt)).symm⟩
        · exact Or.inl ⟨(hSetNe _ k1 hEq1).trans (hSetNe _ k2 hEq2).symm,
            (hSetNe _ k1 hEq1).trans (hSetNe _ k2 hEq2).symm,
            (hSetNe _ k1 hEq1).trans (hSetNe _ k2 hEq2).symm⟩

theorem r2a2CapStep_prev_eq (w : Acorn.Wire.WireInterface) (s1 s2 : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hCfg : s1.cfg = s2.cfg) (hRng : s1.rng = s2.rng)
    (hSp : s1.sparse = s2.sparse) (hHead : s1.head = s2.head) :
    let r1 := r2a2CapStep w s1 percept
    let r2 := r2a2CapStep w s2 percept
    r1.1 = r2.1 ∧
    ∃ pr1 pr2, r1.2.prev = some pr1 ∧ r2.2.prev = some pr2 ∧
      pr1.obs = pr2.obs ∧ pr1.action = pr2.action ∧ pr1.qVal = pr2.qVal ∧
      (∀ u : Nat,
        (pr1.feats[u]? = pr2.feats[u]? ∧ pr1.pPre[u]? = pr2.pPre[u]? ∧
          pr1.qPre[u]? = pr2.qPre[u]?) ∨
        (pr1.feats[u]? = some .zero ∧ pr1.pPre[u]? = some .zero ∧
          pr1.qPre[u]? = some .zero) ∨
        (pr2.feats[u]? = some .zero ∧ pr2.pPre[u]? = some .zero ∧
          pr2.qPre[u]? = some .zero)) := by
  let obs := (encodeObsCosted defaultR2A2CapOps s2.cfg percept.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps s2 obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps s2 obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps s2.cfg qVals percept.available s2.rng).val
  have hObs : (encodeObsCosted defaultR2A2CapOps s1.cfg percept.obs).val = obs := by
    dsimp only [obs]; rw [hCfg]
  have hFwd : (forwardBankCosted defaultR2A2CapOps s1 obs).val = fwd := by
    dsimp only [fwd]; unfold forwardBankCosted; dsimp only; rw [hCfg, hSp]
  have hQ : (evalQValuesCosted defaultR2A2CapOps s1 obs fwd.1).val = qVals := by
    dsimp only [qVals]; unfold evalQValuesCosted; dsimp only; rw [hCfg, hHead]
  have hSel : (selectActionRawCosted defaultR2A2CapOps s1.cfg qVals percept.available s1.rng).val = sel := by
    dsimp only [sel]; rw [hCfg, hRng]
  have hU1 := r2a2CapStep_eq_of_parts w s1 percept obs fwd qVals sel hObs hFwd hQ hSel
  have hU2 := r2a2CapStep_eq_of_parts w s2 percept obs fwd qVals sel rfl rfl rfl rfl
  have hSz := forwardBank_sizes defaultR2A2CapOps s2 obs
  dsimp only
  rw [hU1, hU2]
  exact ⟨rfl, stepCoreUpdate_prev_eq w s1 s2 obs fwd.1 fwd.2.1 fwd.2.2 _ _ sel.2 _
    hSz.1 hSz.2.1 hSz.2.2⟩


abbrev finiteArrayToVector? (n : Nat) (arr : Array Binary32) :
    Option (Vector Acorn.DiagonalRtu.Finite32 n) :=
  admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n arr

abbrev nonnegFiniteArrayToVector? (n : Nat) (arr : Array Binary32) :
    Option (Vector NonnegFinite32 n) :=
  admitArrayToVector? NonnegFinite32.admit n arr

abbrev boundedArrayToVector? (range : Interval32) (n : Nat)
    (arr : Array Binary32) : Option (Vector (Bounded32 range) n) :=
  admitArrayToVector? (Bounded32.admit range) n arr

abbrev finiteVectorToArray {n : Nat}
    (v : Vector Acorn.DiagonalRtu.Finite32 n) : Array Binary32 :=
  mapVectorToArray Acorn.DiagonalRtu.Finite32.value v

abbrev nonnegFiniteVectorToArray {n : Nat}
    (v : Vector NonnegFinite32 n) : Array Binary32 :=
  mapVectorToArray NonnegFinite32.value v

abbrev boundedVectorToArray {range : Interval32} {n : Nat}
    (v : Vector (Bounded32 range) n) : Array Binary32 :=
  mapVectorToArray Bounded32.value v

abbrev agesToArray (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    Array Nat :=
  mapVectorToArray Fin.val v

private theorem admitArrayRec?_eq_of_all {α : Type} (admit : Binary32 → Option α)
    (arr : Array Binary32) (f : ∀ i, i < arr.size → α)
    (hAdmit : ∀ i (hi : i < arr.size), admit (arr[i]'hi) = some (f i hi)) :
    ∀ (rem i : Nat) (acc : Array α) (hSum : i + rem = arr.size) (hAccSz : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(hAccSz.symm ▸ hj) = f j (by omega)) →
      ∃ out, admitArrayRec? admit arr rem i acc = some out ∧
        ∃ hOutSz : out.size = arr.size,
          ∀ j (hj : j < arr.size), out[j]'(hOutSz.symm ▸ hj) = f j hj := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hSum hAccSz hAcc
    have hOutSz : acc.size = arr.size := by omega
    refine ⟨acc, rfl, hOutSz, fun j hj => ?_⟩
    exact hAcc j (by omega)
  | succ rem ih =>
    intro i acc hSum hAccSz hAcc
    have hi : i < arr.size := by omega
    unfold admitArrayRec?
    simp only [hi, ↓reduceDIte, hAdmit i hi]
    refine ih (i + 1) (acc.push (f i hi)) (by omega) (by rw [Array.size_push]; omega) ?_
    intro j hj
    by_cases hlt : j < i
    · have hjAcc : j < acc.size := by omega
      rw [Array.getElem_push_lt hjAcc]
      exact hAcc j hlt
    · have hjEq : j = i := by omega
      subst hjEq
      have hEqSz : acc.size = j := hAccSz
      simp [Array.getElem_push, hEqSz]

theorem admitArrayToVector?_of_all {α : Type} (admit : Binary32 → Option α)
    (n : Nat) (arr : Array Binary32) (hSz : arr.size = n) (f : ∀ i, i < n → α)
    (hAdmit : ∀ i (hi : i < n), admit (arr[i]'(hSz.symm ▸ hi)) = some (f i hi)) :
    admitArrayToVector? admit n arr = some (Vector.ofFn fun i : Fin n => f i.val i.isLt) := by
  obtain ⟨out, hRec, hOutSz, hGet⟩ :=
    admitArrayRec?_eq_of_all admit arr (fun i hi => f i (hSz ▸ hi))
      (fun i hi => hAdmit i (hSz ▸ hi)) n 0 (Array.mkEmpty n)
      (by omega) rfl (fun j hj => by omega)
  have hOutN : out.size = n := hOutSz.trans hSz
  unfold admitArrayToVector?
  simp only [hSz, ↓reduceDIte, hRec, hOutN, Option.some.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_mk, Vector.getElem_ofFn]
  exact hGet i (hSz.symm ▸ hi)

theorem finiteVectorToArray_size {n : Nat} (v : Vector Acorn.DiagonalRtu.Finite32 n) :
    (finiteVectorToArray v).size = n := by
  unfold finiteVectorToArray mapVectorToArray
  rw [Array.size_map, v.size_toArray]

theorem nonnegFiniteVectorToArray_size {n : Nat} (v : Vector NonnegFinite32 n) :
    (nonnegFiniteVectorToArray v).size = n := by
  unfold nonnegFiniteVectorToArray mapVectorToArray
  rw [Array.size_map, v.size_toArray]

theorem boundedVectorToArray_size {range : Interval32} {n : Nat} (v : Vector (Bounded32 range) n) :
    (boundedVectorToArray v).size = n := by
  unfold boundedVectorToArray mapVectorToArray
  rw [Array.size_map, v.size_toArray]

theorem finiteVectorToArray_getElem {n : Nat} (v : Vector Acorn.DiagonalRtu.Finite32 n)
    (i : Nat) (hi : i < (finiteVectorToArray v).size) :
    (finiteVectorToArray v)[i]'hi = (v[i]'(finiteVectorToArray_size v ▸ hi)).value := by
  unfold finiteVectorToArray mapVectorToArray at hi ⊢
  rw [Array.getElem_map]
  rfl

theorem nonnegFiniteVectorToArray_getElem {n : Nat} (v : Vector NonnegFinite32 n)
    (i : Nat) (hi : i < (nonnegFiniteVectorToArray v).size) :
    (nonnegFiniteVectorToArray v)[i]'hi =
      (v[i]'(nonnegFiniteVectorToArray_size v ▸ hi)).value := by
  unfold nonnegFiniteVectorToArray mapVectorToArray at hi ⊢
  rw [Array.getElem_map]
  rfl

theorem boundedVectorToArray_getElem {range : Interval32} {n : Nat}
    (v : Vector (Bounded32 range) n) (i : Nat) (hi : i < (boundedVectorToArray v).size) :
    (boundedVectorToArray v)[i]'hi = (v[i]'(boundedVectorToArray_size v ▸ hi)).value := by
  unfold boundedVectorToArray mapVectorToArray at hi ⊢
  rw [Array.getElem_map]
  rfl

theorem finiteArrayToVector?_of_all (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ∀ i (hi : i < n), (arr[i]'(hSz.symm ▸ hi)).Finite) :
    finiteArrayToVector? n arr =
      some (Vector.ofFn fun i : Fin n => ⟨arr[i.val]'(hSz.symm ▸ i.isLt), hFin i.val i.isLt⟩) := by
  unfold finiteArrayToVector?
  exact admitArrayToVector?_of_all Acorn.DiagonalRtu.Finite32.admit n arr hSz
    (fun i hi => ⟨arr[i]'(hSz.symm ▸ hi), hFin i hi⟩)
    (fun i hi => by
      unfold Acorn.DiagonalRtu.Finite32.admit
      simp only [hFin i hi, ↓reduceDIte])

theorem nonnegFiniteArrayToVector?_of_all (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ∀ i (hi : i < n), NonnegFinite (arr[i]'(hSz.symm ▸ hi))) :
    nonnegFiniteArrayToVector? n arr =
      some (Vector.ofFn fun i : Fin n =>
        ⟨arr[i.val]'(hSz.symm ▸ i.isLt), (hNn i.val i.isLt).1, (hNn i.val i.isLt).2⟩) := by
  unfold nonnegFiniteArrayToVector?
  exact admitArrayToVector?_of_all NonnegFinite32.admit n arr hSz
    (fun i hi => ⟨arr[i]'(hSz.symm ▸ hi), (hNn i hi).1, (hNn i hi).2⟩)
    (fun i hi => NonnegFinite32.admit_of_nonnegFinite _ (hNn i hi))

theorem boundedArrayToVector?_of_all (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n)
    (hBnd : ∀ i (hi : i < n), range.Contains (arr[i]'(hSz.symm ▸ hi))) :
    boundedArrayToVector? range n arr =
      some (Vector.ofFn fun i : Fin n => ⟨arr[i.val]'(hSz.symm ▸ i.isLt), hBnd i.val i.isLt⟩) := by
  unfold boundedArrayToVector?
  exact admitArrayToVector?_of_all (Bounded32.admit range) n arr hSz
    (fun i hi => ⟨arr[i]'(hSz.symm ▸ hi), hBnd i hi⟩)
    (fun i hi => by
      unfold Bounded32.admit
      simp only [hBnd i hi, ↓reduceDIte])

theorem finiteVectorToArray_ofFn (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ∀ i (hi : i < n), (arr[i]'(hSz.symm ▸ hi)).Finite) :
    finiteVectorToArray
      (Vector.ofFn fun i : Fin n =>
        (⟨arr[i.val]'(hSz.symm ▸ i.isLt), hFin i.val i.isLt⟩ : Acorn.DiagonalRtu.Finite32)) =
      arr := by
  apply Array.ext
  · rw [finiteVectorToArray_size, hSz]
  · intro i hi1 hi2
    rw [finiteVectorToArray_getElem, Vector.getElem_ofFn]

theorem nonnegFiniteVectorToArray_ofFn (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ∀ i (hi : i < n), NonnegFinite (arr[i]'(hSz.symm ▸ hi))) :
    nonnegFiniteVectorToArray
      (Vector.ofFn fun i : Fin n =>
        (⟨arr[i.val]'(hSz.symm ▸ i.isLt), (hNn i.val i.isLt).1, (hNn i.val i.isLt).2⟩ :
          NonnegFinite32)) =
      arr := by
  apply Array.ext
  · rw [nonnegFiniteVectorToArray_size, hSz]
  · intro i hi1 hi2
    rw [nonnegFiniteVectorToArray_getElem, Vector.getElem_ofFn]

theorem boundedVectorToArray_ofFn (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n)
    (hBnd : ∀ i (hi : i < n), range.Contains (arr[i]'(hSz.symm ▸ hi))) :
    boundedVectorToArray
      (Vector.ofFn fun i : Fin n =>
        (⟨arr[i.val]'(hSz.symm ▸ i.isLt), hBnd i.val i.isLt⟩ : Bounded32 range)) =
      arr := by
  apply Array.ext
  · rw [boundedVectorToArray_size, hSz]
  · intro i hi1 hi2
    rw [boundedVectorToArray_getElem, Vector.getElem_ofFn]

private theorem finite32_ext {a b : Acorn.DiagonalRtu.Finite32}
    (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

private theorem nonnegFinite32_ext {a b : NonnegFinite32}
    (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

private theorem bounded32_ext {range : Interval32} {a b : Bounded32 range}
    (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

private theorem finiteArrayToVector?_toArray {n : Nat}
    (v : Vector Acorn.DiagonalRtu.Finite32 n) :
    finiteArrayToVector? n (finiteVectorToArray v) = some v := by
  have hOf := finiteArrayToVector?_of_all n (finiteVectorToArray v) (finiteVectorToArray_size v)
    (fun i hi => by
      rw [finiteVectorToArray_getElem]
      exact v[i].finite)
  rw [hOf]
  apply congrArg some
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact finite32_ext (finiteVectorToArray_getElem v i ((finiteVectorToArray_size v).symm ▸ hi))

private theorem nonnegFiniteArrayToVector?_toArray {n : Nat}
    (v : Vector NonnegFinite32 n) :
    nonnegFiniteArrayToVector? n (nonnegFiniteVectorToArray v) = some v := by
  have hOf := nonnegFiniteArrayToVector?_of_all n (nonnegFiniteVectorToArray v)
    (nonnegFiniteVectorToArray_size v)
    (fun i hi => by
      rw [nonnegFiniteVectorToArray_getElem]
      exact ⟨v[i].finite, v[i].nonneg⟩)
  rw [hOf]
  apply congrArg some
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact nonnegFinite32_ext
    (nonnegFiniteVectorToArray_getElem v i ((nonnegFiniteVectorToArray_size v).symm ▸ hi))

private theorem boundedArrayToVector?_toArray {range : Interval32} {n : Nat}
    (v : Vector (Bounded32 range) n) :
    boundedArrayToVector? range n (boundedVectorToArray v) = some v := by
  have hOf := boundedArrayToVector?_of_all range n (boundedVectorToArray v)
    (boundedVectorToArray_size v)
    (fun i hi => by
      rw [boundedVectorToArray_getElem]
      exact v[i].legal)
  rw [hOf]
  apply congrArg some
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  exact bounded32_ext (boundedVectorToArray_getElem v i ((boundedVectorToArray_size v).symm ▸ hi))

theorem admitNonZeroXoshiro_self (rng : Acorn.CompactTrunk.NonZeroXoshiro) :
    Acorn.CompactTrunk.admitNonZeroXoshiro rng.val = some rng := by
  unfold Acorn.CompactTrunk.admitNonZeroXoshiro
  simp [(Acorn.CompactTrunk.xoshiroNonZero_iff rng.val).mpr rng.property]

theorem agesToArray_size (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    (agesToArray v).size = r2a2CapBankSize := by
  unfold agesToArray mapVectorToArray
  rw [Array.size_map, v.size_toArray]

private theorem agesToVector?_agesToArray (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    agesToVector? (agesToArray v) = some v := by
  unfold agesToVector?
  have hSz := agesToArray_size v
  simp only [hSz, ↓reduceDIte, Option.some.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, agesToArray, mapVectorToArray, Array.getElem_map]
  exact satMaturity_self v[i]

private theorem finiteArrayToVector?_toArray_nl (a : Nat)
    (v : Vector Acorn.DiagonalRtu.Finite32 (a * r2a2CapBankSize)) :
    finiteArrayToVector? (a * r2a2CapObsDim) (finiteVectorToArray v) = some v :=
  finiteArrayToVector?_toArray v

private theorem nonnegFiniteArrayToVector?_toArray_nl (a : Nat)
    (v : Vector NonnegFinite32 (a * r2a2CapBankSize)) :
    nonnegFiniteArrayToVector? (a * r2a2CapObsDim) (nonnegFiniteVectorToArray v) = some v :=
  nonnegFiniteArrayToVector?_toArray v

private theorem boundedArrayToVector?_toArray_nl (range : Interval32) (a : Nat)
    (v : Vector (Bounded32 range) (a * r2a2CapBankSize)) :
    boundedArrayToVector? range (a * r2a2CapObsDim) (boundedVectorToArray v) = some v :=
  boundedArrayToVector?_toArray v

theorem R2A2CapSnapshot.ofState_toState (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) :
    R2A2CapSnapshot.ofState w (snap.toState w) = some snap := by
  cases snap with
  | mk rng stepCount gtAccrual sigmaR sparse head stats prev =>
    unfold R2A2CapSnapshot.ofState R2A2CapSnapshot.toState
    unfold sparseOfParams? sparseToParams readoutOfParams?
      readoutToParams statsOfUnitStats? statsToUnitStats
    dsimp only
    simp only [admitNonZeroXoshiro_self, Acorn.DiagonalRtu.Finite32.admit_self,
      NonnegFinite32.admit_self,
      finiteArrayToVector?_toArray, nonnegFiniteArrayToVector?_toArray,
      boundedArrayToVector?_toArray,
      finiteArrayToVector?_toArray_nl, nonnegFiniteArrayToVector?_toArray_nl,
      boundedArrayToVector?_toArray_nl,
      agesToVector?_agesToArray, satMaturity_self, bind, Option.bind]
    cases prev with
    | none => rfl
    | some p =>
      cases p
      unfold prevOfRecord? prevToRecord
      simp only [Option.map_some, finiteArrayToVector?_toArray,
        Acorn.DiagonalRtu.Finite32.admit_self, bind, Option.bind]

@[expose] def mkFiniteVec (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ArrayAll Binary32.Finite arr) : Vector Acorn.DiagonalRtu.Finite32 n :=
  Vector.ofFn fun i : Fin n => ⟨arr[i.val]'(hSz.symm ▸ i.isLt), hFin i.val (hSz.symm ▸ i.isLt)⟩

@[expose] def mkNonnegFiniteVec (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ArrayAll NonnegFinite arr) : Vector NonnegFinite32 n :=
  Vector.ofFn fun i : Fin n =>
    ⟨arr[i.val]'(hSz.symm ▸ i.isLt),
      (hNn i.val (hSz.symm ▸ i.isLt)).1, (hNn i.val (hSz.symm ▸ i.isLt)).2⟩

@[expose] def mkBoundedVec (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hBnd : ArrayAll range.Contains arr) : Vector (Bounded32 range) n :=
  Vector.ofFn fun i : Fin n => ⟨arr[i.val]'(hSz.symm ▸ i.isLt), hBnd i.val (hSz.symm ▸ i.isLt)⟩

private theorem mkFiniteVec_toArray (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hFin : ArrayAll Binary32.Finite arr) :
    finiteVectorToArray (mkFiniteVec n arr hSz hFin) = arr :=
  finiteVectorToArray_ofFn n arr hSz (fun i hi => hFin i (hSz.symm ▸ hi))

private theorem mkNonnegFiniteVec_toArray (n : Nat) (arr : Array Binary32) (hSz : arr.size = n)
    (hNn : ArrayAll NonnegFinite arr) :
    nonnegFiniteVectorToArray (mkNonnegFiniteVec n arr hSz hNn) = arr :=
  nonnegFiniteVectorToArray_ofFn n arr hSz (fun i hi => hNn i (hSz.symm ▸ hi))

private theorem mkBoundedVec_toArray (range : Interval32) (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hBnd : ArrayAll range.Contains arr) :
    boundedVectorToArray (mkBoundedVec range n arr hSz hBnd) = arr :=
  boundedVectorToArray_ofFn range n arr hSz (fun i hi => hBnd i (hSz.symm ▸ hi))

private theorem finiteArrayToVector?_mkFiniteVec (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hFin : ArrayAll Binary32.Finite arr) :
    admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n arr =
      some (mkFiniteVec n arr hSz hFin) :=
  finiteArrayToVector?_of_all n arr hSz (fun i hi => hFin i (hSz.symm ▸ hi))

private theorem nonnegFiniteArrayToVector?_mkNonnegFiniteVec (n : Nat) (arr : Array Binary32)
    (hSz : arr.size = n) (hNn : ArrayAll NonnegFinite arr) :
    admitArrayToVector? NonnegFinite32.admit n arr =
      some (mkNonnegFiniteVec n arr hSz hNn) :=
  nonnegFiniteArrayToVector?_of_all n arr hSz (fun i hi => hNn i (hSz.symm ▸ hi))

private theorem boundedArrayToVector?_mkBoundedVec (range : Interval32) (n : Nat)
    (arr : Array Binary32) (hSz : arr.size = n) (hBnd : ArrayAll range.Contains arr) :
    admitArrayToVector? (Bounded32.admit range) n arr =
      some (mkBoundedVec range n arr hSz hBnd) :=
  boundedArrayToVector?_of_all range n arr hSz (fun i hi => hBnd i (hSz.symm ▸ hi))

private theorem finiteVectorToArray_all {n : Nat} (v : Vector Acorn.DiagonalRtu.Finite32 n) :
    ArrayAll Binary32.Finite (finiteVectorToArray v) := by
  intro i hi
  rw [finiteVectorToArray_getElem]
  exact (v[i]'(finiteVectorToArray_size v ▸ hi)).finite

private theorem nonnegFiniteVectorToArray_all {n : Nat} (v : Vector NonnegFinite32 n) :
    ArrayAll NonnegFinite (nonnegFiniteVectorToArray v) := by
  intro i hi
  rw [nonnegFiniteVectorToArray_getElem]
  exact ⟨(v[i]'(nonnegFiniteVectorToArray_size v ▸ hi)).finite,
    (v[i]'(nonnegFiniteVectorToArray_size v ▸ hi)).nonneg⟩

private theorem boundedVectorToArray_all {range : Interval32} {n : Nat}
    (v : Vector (Bounded32 range) n) :
    ArrayAll range.Contains (boundedVectorToArray v) := by
  intro i hi
  rw [boundedVectorToArray_getElem]
  exact (v[i]'(boundedVectorToArray_size v ▸ hi)).legal

@[expose] def prevOfWellFormedOpt (w : Acorn.Wire.WireInterface)
    (opt : Option (PrevRecord w.iface.maxActions.word.toNat))
    (hPrev : match opt with
      | none => True
      | some pr =>
        pr.obs.size = (Config.forWire w).obsDim ∧
        ArrayAll Binary32.Finite pr.obs ∧
        pr.feats.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.feats ∧
        pr.pPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.pPre ∧
        pr.qPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.qPre ∧
        pr.qVal.Finite) :
    Option (PrevSnapshot w.iface.maxActions.word.toNat) :=
  match opt, hPrev with
  | none, _ => none
  | some p, hPr =>
    have h1 : p.obs.size = r2a2CapObsDim := hPr.1
    have h2 : p.feats.size = r2a2CapBankSize := hPr.2.2.1
    have h3 : p.pPre.size = r2a2CapBankSize := hPr.2.2.2.2.1
    have h4 : p.qPre.size = r2a2CapBankSize := hPr.2.2.2.2.2.2.1
    some
      ⟨mkFiniteVec r2a2CapObsDim p.obs h1 hPr.2.1,
       mkFiniteVec r2a2CapBankSize p.feats h2 hPr.2.2.2.1,
       mkFiniteVec r2a2CapBankSize p.pPre h3 hPr.2.2.2.2.2.1,
       mkFiniteVec r2a2CapBankSize p.qPre h4 hPr.2.2.2.2.2.2.2.1,
       p.action,
       ⟨p.qVal, hPr.2.2.2.2.2.2.2.2⟩⟩

@[expose, noinline] def R2A2CapSnapshot.ofWellFormed (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) : R2A2CapSnapshot w :=
  have hVW : s.sparse.valW.size = r2a2CapSparseCount := by
    simpa [Config.forWire, r2a2CapSparseCount] using hWf.valWSize
  have hVB : s.sparse.valB.size = r2a2CapBankSize := hWf.valBSize
  have hGW : s.sparse.gateW.size = r2a2CapSparseCount := by
    simpa [Config.forWire, r2a2CapSparseCount] using hWf.gateWSize
  have hGB : s.sparse.gateB.size = r2a2CapBankSize := hWf.gateBSize
  have hVS : s.sparse.vSp.size = r2a2CapBankSize := hWf.vSpSize
  have hWL : s.head.wLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.wLinSize
  have hBL : s.head.betaLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.betaLinSize
  have hHL : s.head.hLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.hLinSize
  have hVL : s.head.vLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.vLinSize
  have hWN : s.head.wNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.wNlSize
  have hBN : s.head.betaNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.betaNlSize
  have hHN : s.head.hNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.hNlSize
  have hVN : s.head.vNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.vNlSize
  have hWB : s.head.wBias.size = w.iface.maxActions.word.toNat := hWf.wBiasSize
  have hBB : s.head.betaBias.size = w.iface.maxActions.word.toNat := hWf.betaBiasSize
  have hHB : s.head.hBias.size = w.iface.maxActions.word.toNat := hWf.hBiasSize
  have hVBias : s.head.vBias.size = w.iface.maxActions.word.toNat := hWf.vBiasSize
  have hFM : s.stats.fMean.size = r2a2CapBankSize := hWf.fMeanSize
  have hFV : s.stats.fVar.size = r2a2CapBankSize := hWf.fVarSize
  have hRU : s.stats.rankUtil.size = r2a2CapBankSize := hWf.rankUtilSize
  have hUA : s.stats.unitAge.size = r2a2CapBankSize := hWf.unitAgeSize
  let sp : SparseSnapshot :=
    ⟨mkFiniteVec r2a2CapSparseCount s.sparse.valW hVW hWf.valWFinite,
     mkFiniteVec r2a2CapBankSize s.sparse.valB hVB hWf.valBFinite,
     mkFiniteVec r2a2CapSparseCount s.sparse.gateW hGW hWf.gateWFinite,
     mkFiniteVec r2a2CapBankSize s.sparse.gateB hGB hWf.gateBFinite,
     mkNonnegFiniteVec r2a2CapBankSize s.sparse.vSp hVS hWf.vSpNonneg⟩
  let hd : ReadoutSnapshot w.iface.maxActions.word.toNat :=
    ⟨mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) s.head.wLin hWL hWf.wLinFinite,
     mkBoundedVec r2a2CapBetaLinRange (w.iface.maxActions.word.toNat * r2a2CapObsDim)
       s.head.betaLin hBL hWf.betaLinBounded,
     mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) s.head.hLin hHL hWf.hLinFinite,
     mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim)
       s.head.vLin hVL hWf.vLinNonneg,
     mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) s.head.wNl hWN hWf.wNlFinite,
     mkBoundedVec r2a2CapBetaNlRange (w.iface.maxActions.word.toNat * r2a2CapBankSize)
       s.head.betaNl hBN hWf.betaNlBounded,
     mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) s.head.hNl hHN hWf.hNlFinite,
     mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize)
       s.head.vNl hVN hWf.vNlNonneg,
     mkFiniteVec w.iface.maxActions.word.toNat s.head.wBias hWB hWf.wBiasFinite,
     mkBoundedVec r2a2CapBetaBiasRange w.iface.maxActions.word.toNat
       s.head.betaBias hBB hWf.betaBiasBounded,
     mkFiniteVec w.iface.maxActions.word.toNat s.head.hBias hHB hWf.hBiasFinite,
     mkNonnegFiniteVec w.iface.maxActions.word.toNat s.head.vBias hVBias hWf.vBiasNonneg⟩
  let st : UnitStatsSnapshot :=
    ⟨mkFiniteVec r2a2CapBankSize s.stats.fMean hFM hWf.fMeanFinite,
     mkFiniteVec r2a2CapBankSize s.stats.fVar hFV hWf.fVarFinite,
     mkFiniteVec r2a2CapBankSize s.stats.rankUtil hRU hWf.rankUtilFinite,
     Vector.ofFn fun i : Fin r2a2CapBankSize =>
       satMaturity (s.stats.unitAge[i.val]'(hUA.symm ▸ i.isLt))⟩
  let pr : Option (PrevSnapshot w.iface.maxActions.word.toNat) :=
    prevOfWellFormedOpt w s.prev hWf.prevWf
  ⟨⟨s.rng, hWf.rngNonzero⟩, satMaturity s.stepCount, ⟨s.gtAccrual, hWf.gtAccrualFinite⟩,
    ⟨s.sigmaR, hWf.sigmaRNonneg.1, hWf.sigmaRNonneg.2⟩, sp, hd, st, pr⟩

theorem R2A2CapSnapshot.toState_wellFormed (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) : WellFormedState w (snap.toState w) := by
  refine
    { cfgEq := rfl
      rngNonzero := snap.rng.property
      gtAccrualFinite := snap.gtAccrual.finite
      sigmaRNonneg := ⟨snap.sigmaR.finite, snap.sigmaR.nonneg⟩
      valWSize := by
        unfold R2A2CapSnapshot.toState sparseToParams
        simpa [Config.forWire, r2a2CapSparseCount] using finiteVectorToArray_size snap.sparse.valW
      valWFinite := finiteVectorToArray_all snap.sparse.valW
      valBSize := finiteVectorToArray_size snap.sparse.valB
      valBFinite := finiteVectorToArray_all snap.sparse.valB
      gateWSize := by
        unfold R2A2CapSnapshot.toState sparseToParams
        simpa [Config.forWire, r2a2CapSparseCount] using finiteVectorToArray_size snap.sparse.gateW
      gateWFinite := finiteVectorToArray_all snap.sparse.gateW
      gateBSize := finiteVectorToArray_size snap.sparse.gateB
      gateBFinite := finiteVectorToArray_all snap.sparse.gateB
      vSpSize := nonnegFiniteVectorToArray_size snap.sparse.vSp
      vSpNonneg := nonnegFiniteVectorToArray_all snap.sparse.vSp
      wLinSize := finiteVectorToArray_size snap.head.wLin
      wLinFinite := finiteVectorToArray_all snap.head.wLin
      betaLinSize := boundedVectorToArray_size snap.head.betaLin
      betaLinBounded := boundedVectorToArray_all snap.head.betaLin
      hLinSize := finiteVectorToArray_size snap.head.hLin
      hLinFinite := finiteVectorToArray_all snap.head.hLin
      vLinSize := nonnegFiniteVectorToArray_size snap.head.vLin
      vLinNonneg := nonnegFiniteVectorToArray_all snap.head.vLin
      wNlSize := finiteVectorToArray_size snap.head.wNl
      wNlFinite := finiteVectorToArray_all snap.head.wNl
      betaNlSize := boundedVectorToArray_size snap.head.betaNl
      betaNlBounded := boundedVectorToArray_all snap.head.betaNl
      hNlSize := finiteVectorToArray_size snap.head.hNl
      hNlFinite := finiteVectorToArray_all snap.head.hNl
      vNlSize := nonnegFiniteVectorToArray_size snap.head.vNl
      vNlNonneg := nonnegFiniteVectorToArray_all snap.head.vNl
      wBiasSize := finiteVectorToArray_size snap.head.wBias
      wBiasFinite := finiteVectorToArray_all snap.head.wBias
      betaBiasSize := boundedVectorToArray_size snap.head.betaBias
      betaBiasBounded := boundedVectorToArray_all snap.head.betaBias
      hBiasSize := finiteVectorToArray_size snap.head.hBias
      hBiasFinite := finiteVectorToArray_all snap.head.hBias
      vBiasSize := nonnegFiniteVectorToArray_size snap.head.vBias
      vBiasNonneg := nonnegFiniteVectorToArray_all snap.head.vBias
      fMeanSize := finiteVectorToArray_size snap.stats.fMean
      fMeanFinite := finiteVectorToArray_all snap.stats.fMean
      fVarSize := finiteVectorToArray_size snap.stats.fVar
      fVarFinite := finiteVectorToArray_all snap.stats.fVar
      rankUtilSize := finiteVectorToArray_size snap.stats.rankUtil
      rankUtilFinite := finiteVectorToArray_all snap.stats.rankUtil
      unitAgeSize := agesToArray_size snap.stats.unitAge
      prevWf := ?_ }
  unfold R2A2CapSnapshot.toState
  dsimp only
  cases hP : snap.prev with
  | none => trivial
  | some p =>
    exact ⟨finiteVectorToArray_size p.obs, finiteVectorToArray_all p.obs,
      finiteVectorToArray_size p.feats, finiteVectorToArray_all p.feats,
      finiteVectorToArray_size p.pPre, finiteVectorToArray_all p.pPre,
      finiteVectorToArray_size p.qPre, finiteVectorToArray_all p.qPre,
      p.qVal.finite⟩


private theorem optionPrev_eq (w : Acorn.Wire.WireInterface)
    (opt : Option (PrevRecord w.iface.maxActions.word.toNat))
    (hPrev : match opt with
      | none => True
      | some pr =>
        pr.obs.size = (Config.forWire w).obsDim ∧
        ArrayAll Binary32.Finite pr.obs ∧
        pr.feats.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.feats ∧
        pr.pPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.pPre ∧
        pr.qPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.qPre ∧
        pr.qVal.Finite) :
    (match opt with
      | none => some none
      | some p => (prevOfRecord? p).map some) = some (prevOfWellFormedOpt w opt hPrev) := by
  cases opt with
  | none => rfl
  | some p =>
    dsimp only [prevOfWellFormedOpt]
    unfold prevOfRecord?
    have h1 : p.obs.size = r2a2CapObsDim := hPrev.1
    have h2 : p.feats.size = r2a2CapBankSize := hPrev.2.2.1
    have h3 : p.pPre.size = r2a2CapBankSize := hPrev.2.2.2.2.1
    have h4 : p.qPre.size = r2a2CapBankSize := hPrev.2.2.2.2.2.2.1
    have hQ : Acorn.DiagonalRtu.Finite32.admit p.qVal = some ⟨p.qVal, hPrev.2.2.2.2.2.2.2.2⟩ := by
      unfold Acorn.DiagonalRtu.Finite32.admit
      simp only [hPrev.2.2.2.2.2.2.2.2, ↓reduceDIte]
    rw [finiteArrayToVector?_mkFiniteVec r2a2CapObsDim p.obs h1 hPrev.2.1,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize p.feats h2 hPrev.2.2.2.1,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize p.pPre h3 hPrev.2.2.2.2.2.1,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize p.qPre h4 hPrev.2.2.2.2.2.2.2.1, hQ]
    rfl

private theorem prevRecord_mk_eq {n : Nat} (p : PrevRecord n) {o f pp qp : Array Binary32}
    (ho : o = p.obs) (hf : f = p.feats) (hp : pp = p.pPre) (hq : qp = p.qPre) :
    PrevRecord.mk o f pp qp p.action p.qVal = p := by
  cases p; subst ho; subst hf; subst hp; subst hq; rfl

private theorem sparseParams_mk_eq (sp : SparseParams) {vw vb gw gb vs : Array Binary32}
    (h1 : vw = sp.valW) (h2 : vb = sp.valB) (h3 : gw = sp.gateW) (h4 : gb = sp.gateB)
    (h5 : vs = sp.vSp) :
    SparseParams.mk vw vb gw gb vs = sp := by
  cases sp; subst h1; subst h2; subst h3; subst h4; subst h5; rfl

private theorem readoutParams_mk_eq (hd : ReadoutParams)
    {wl bl hl vl wn bn hn vn wb bb hb vb : Array Binary32}
    (h1 : wl = hd.wLin) (h2 : bl = hd.betaLin) (h3 : hl = hd.hLin) (h4 : vl = hd.vLin)
    (h5 : wn = hd.wNl) (h6 : bn = hd.betaNl) (h7 : hn = hd.hNl) (h8 : vn = hd.vNl)
    (h9 : wb = hd.wBias) (h10 : bb = hd.betaBias) (h11 : hb = hd.hBias) (h12 : vb = hd.vBias) :
    ReadoutParams.mk wl bl hl vl wn bn hn vn wb bb hb vb = hd := by
  cases hd
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  subst h7; subst h8; subst h9; subst h10; subst h11; subst h12
  rfl

private theorem optionPrev_map_toRecord (w : Acorn.Wire.WireInterface)
    (opt : Option (PrevRecord w.iface.maxActions.word.toNat))
    (hPrev : match opt with
      | none => True
      | some pr =>
        pr.obs.size = (Config.forWire w).obsDim ∧
        ArrayAll Binary32.Finite pr.obs ∧
        pr.feats.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.feats ∧
        pr.pPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.pPre ∧
        pr.qPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.qPre ∧
        pr.qVal.Finite) :
    (prevOfWellFormedOpt w opt hPrev).map prevToRecord = opt := by
  cases opt with
  | none => rfl
  | some p =>
    dsimp only [prevOfWellFormedOpt, prevToRecord, Option.map_some]
    exact congrArg some (prevRecord_mk_eq p (mkFiniteVec_toArray _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkFiniteVec_toArray _ _ _ _) (mkFiniteVec_toArray _ _ _ _))

private theorem optionPrev_isSome (w : Acorn.Wire.WireInterface)
    (opt : Option (PrevRecord w.iface.maxActions.word.toNat))
    (hPrev : match opt with
      | none => True
      | some pr =>
        pr.obs.size = (Config.forWire w).obsDim ∧
        ArrayAll Binary32.Finite pr.obs ∧
        pr.feats.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.feats ∧
        pr.pPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.pPre ∧
        pr.qPre.size = (Config.forWire w).bankSize ∧
        ArrayAll Binary32.Finite pr.qPre ∧
        pr.qVal.Finite) :
    (prevOfWellFormedOpt w opt hPrev).isSome = opt.isSome := by
  cases opt <;> rfl

theorem R2A2CapSnapshot.ofState_ofWellFormed (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    R2A2CapSnapshot.ofState w s = some (R2A2CapSnapshot.ofWellFormed w s hWf) := by
  have hVW : s.sparse.valW.size = r2a2CapSparseCount := by
    simpa [Config.forWire, r2a2CapSparseCount] using hWf.valWSize
  have hVB : s.sparse.valB.size = r2a2CapBankSize := hWf.valBSize
  have hGW : s.sparse.gateW.size = r2a2CapSparseCount := by
    simpa [Config.forWire, r2a2CapSparseCount] using hWf.gateWSize
  have hGB : s.sparse.gateB.size = r2a2CapBankSize := hWf.gateBSize
  have hVS : s.sparse.vSp.size = r2a2CapBankSize := hWf.vSpSize
  have hWL : s.head.wLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.wLinSize
  have hBL : s.head.betaLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.betaLinSize
  have hHL : s.head.hLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.hLinSize
  have hVL : s.head.vLin.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWf.vLinSize
  have hWN : s.head.wNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.wNlSize
  have hBN : s.head.betaNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.betaNlSize
  have hHN : s.head.hNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.hNlSize
  have hVN : s.head.vNl.size = w.iface.maxActions.word.toNat * r2a2CapBankSize := hWf.vNlSize
  have hWB : s.head.wBias.size = w.iface.maxActions.word.toNat := hWf.wBiasSize
  have hBB : s.head.betaBias.size = w.iface.maxActions.word.toNat := hWf.betaBiasSize
  have hHB : s.head.hBias.size = w.iface.maxActions.word.toNat := hWf.hBiasSize
  have hVBias : s.head.vBias.size = w.iface.maxActions.word.toNat := hWf.vBiasSize
  have hFM : s.stats.fMean.size = r2a2CapBankSize := hWf.fMeanSize
  have hFV : s.stats.fVar.size = r2a2CapBankSize := hWf.fVarSize
  have hRU : s.stats.rankUtil.size = r2a2CapBankSize := hWf.rankUtilSize
  have hUA : s.stats.unitAge.size = r2a2CapBankSize := hWf.unitAgeSize
  have hRng : Acorn.CompactTrunk.admitNonZeroXoshiro s.rng = some ⟨s.rng, hWf.rngNonzero⟩ :=
    admitNonZeroXoshiro_self ⟨s.rng, hWf.rngNonzero⟩
  have hGt : Acorn.DiagonalRtu.Finite32.admit s.gtAccrual = some ⟨s.gtAccrual, hWf.gtAccrualFinite⟩ := by
    unfold Acorn.DiagonalRtu.Finite32.admit
    simp only [hWf.gtAccrualFinite, ↓reduceDIte]
  have hSig : NonnegFinite32.admit s.sigmaR =
      some ⟨s.sigmaR, hWf.sigmaRNonneg.1, hWf.sigmaRNonneg.2⟩ :=
    NonnegFinite32.admit_of_nonnegFinite s.sigmaR hWf.sigmaRNonneg
  have hSp : sparseOfParams? s.sparse =
      some ⟨mkFiniteVec r2a2CapSparseCount s.sparse.valW hVW hWf.valWFinite,
            mkFiniteVec r2a2CapBankSize s.sparse.valB hVB hWf.valBFinite,
            mkFiniteVec r2a2CapSparseCount s.sparse.gateW hGW hWf.gateWFinite,
            mkFiniteVec r2a2CapBankSize s.sparse.gateB hGB hWf.gateBFinite,
            mkNonnegFiniteVec r2a2CapBankSize s.sparse.vSp hVS hWf.vSpNonneg⟩ := by
    unfold sparseOfParams?
    rw [finiteArrayToVector?_mkFiniteVec r2a2CapSparseCount s.sparse.valW hVW hWf.valWFinite,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize s.sparse.valB hVB hWf.valBFinite,
      finiteArrayToVector?_mkFiniteVec r2a2CapSparseCount s.sparse.gateW hGW hWf.gateWFinite,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize s.sparse.gateB hGB hWf.gateBFinite,
      nonnegFiniteArrayToVector?_mkNonnegFiniteVec r2a2CapBankSize s.sparse.vSp hVS hWf.vSpNonneg]
    rfl
  have hHd : readoutOfParams? w.iface.maxActions.word.toNat s.head =
      some ⟨mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) s.head.wLin hWL hWf.wLinFinite,
            mkBoundedVec r2a2CapBetaLinRange (w.iface.maxActions.word.toNat * r2a2CapObsDim)
              s.head.betaLin hBL hWf.betaLinBounded,
            mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim) s.head.hLin hHL hWf.hLinFinite,
            mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapObsDim)
              s.head.vLin hVL hWf.vLinNonneg,
            mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) s.head.wNl hWN hWf.wNlFinite,
            mkBoundedVec r2a2CapBetaNlRange (w.iface.maxActions.word.toNat * r2a2CapBankSize)
              s.head.betaNl hBN hWf.betaNlBounded,
            mkFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize) s.head.hNl hHN hWf.hNlFinite,
            mkNonnegFiniteVec (w.iface.maxActions.word.toNat * r2a2CapBankSize)
              s.head.vNl hVN hWf.vNlNonneg,
            mkFiniteVec w.iface.maxActions.word.toNat s.head.wBias hWB hWf.wBiasFinite,
            mkBoundedVec r2a2CapBetaBiasRange w.iface.maxActions.word.toNat
              s.head.betaBias hBB hWf.betaBiasBounded,
            mkFiniteVec w.iface.maxActions.word.toNat s.head.hBias hHB hWf.hBiasFinite,
            mkNonnegFiniteVec w.iface.maxActions.word.toNat s.head.vBias hVBias hWf.vBiasNonneg⟩ := by
    unfold readoutOfParams?
    dsimp only
    have hWN' : s.head.wNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hWN
    have hBN' : s.head.betaNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hBN
    have hHN' : s.head.hNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hHN
    have hVN' : s.head.vNl.size = w.iface.maxActions.word.toNat * r2a2CapObsDim := hVN
    rw [finiteArrayToVector?_mkFiniteVec _ s.head.wLin hWL hWf.wLinFinite,
      boundedArrayToVector?_mkBoundedVec r2a2CapBetaLinRange _ s.head.betaLin hBL hWf.betaLinBounded,
      finiteArrayToVector?_mkFiniteVec _ s.head.hLin hHL hWf.hLinFinite,
      nonnegFiniteArrayToVector?_mkNonnegFiniteVec _ s.head.vLin hVL hWf.vLinNonneg,
      finiteArrayToVector?_mkFiniteVec _ s.head.wNl hWN' hWf.wNlFinite,
      boundedArrayToVector?_mkBoundedVec r2a2CapBetaNlRange _ s.head.betaNl hBN' hWf.betaNlBounded,
      finiteArrayToVector?_mkFiniteVec _ s.head.hNl hHN' hWf.hNlFinite,
      nonnegFiniteArrayToVector?_mkNonnegFiniteVec _ s.head.vNl hVN' hWf.vNlNonneg,
      finiteArrayToVector?_mkFiniteVec _ s.head.wBias hWB hWf.wBiasFinite,
      boundedArrayToVector?_mkBoundedVec r2a2CapBetaBiasRange _ s.head.betaBias hBB hWf.betaBiasBounded,
      finiteArrayToVector?_mkFiniteVec _ s.head.hBias hHB hWf.hBiasFinite,
      nonnegFiniteArrayToVector?_mkNonnegFiniteVec _ s.head.vBias hVBias hWf.vBiasNonneg]
    rfl
  have hSt : statsOfUnitStats? s.stats =
      some ⟨mkFiniteVec r2a2CapBankSize s.stats.fMean hFM hWf.fMeanFinite,
            mkFiniteVec r2a2CapBankSize s.stats.fVar hFV hWf.fVarFinite,
            mkFiniteVec r2a2CapBankSize s.stats.rankUtil hRU hWf.rankUtilFinite,
            Vector.ofFn fun i : Fin r2a2CapBankSize =>
              satMaturity (s.stats.unitAge[i.val]'(hUA.symm ▸ i.isLt))⟩ := by
    unfold statsOfUnitStats? agesToVector?
    rw [finiteArrayToVector?_mkFiniteVec r2a2CapBankSize s.stats.fMean hFM hWf.fMeanFinite,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize s.stats.fVar hFV hWf.fVarFinite,
      finiteArrayToVector?_mkFiniteVec r2a2CapBankSize s.stats.rankUtil hRU hWf.rankUtilFinite]
    simp only [hUA, ↓reduceDIte, bind, Option.bind]
  have hPr := optionPrev_eq w s.prev hWf.prevWf
  unfold R2A2CapSnapshot.ofState R2A2CapSnapshot.ofWellFormed
  rw [hRng, hGt, hSig, hSp, hHd, hSt]
  dsimp only [bind, Option.bind]
  generalize hWf.prevWf = hPw at hPr ⊢
  revert hPr hPw
  cases s.prev with
  | none =>
    intro _ _
    rfl
  | some p =>
    intro _ hPr
    dsimp only at hPr ⊢
    rw [hPr]

theorem R2A2CapSnapshot.toState_ofWellFormed_equiv (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    StateEquiv w ((R2A2CapSnapshot.ofWellFormed w s hWf).toState w) s := by
  have hUA : s.stats.unitAge.size = r2a2CapBankSize := hWf.unitAgeSize
  refine ⟨rfl, hWf.cfgEq, rfl, min_400_satMaturity s.stepCount, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    agesToArray_size _, hUA, ?_, ?_⟩
  · unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed sparseToParams
    dsimp only
    exact sparseParams_mk_eq s.sparse (mkFiniteVec_toArray _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkFiniteVec_toArray _ _ _ _) (mkFiniteVec_toArray _ _ _ _)
      (mkNonnegFiniteVec_toArray _ _ _ _)
  · unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed readoutToParams
    dsimp only
    exact readoutParams_mk_eq s.head (mkFiniteVec_toArray _ _ _ _)
      (mkBoundedVec_toArray _ _ _ _ _) (mkFiniteVec_toArray _ _ _ _)
      (mkNonnegFiniteVec_toArray _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkBoundedVec_toArray _ _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkNonnegFiniteVec_toArray _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkBoundedVec_toArray _ _ _ _ _)
      (mkFiniteVec_toArray _ _ _ _) (mkNonnegFiniteVec_toArray _ _ _ _)
  · unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed statsToUnitStats
    dsimp only
    exact mkFiniteVec_toArray _ _ _ _
  · unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed statsToUnitStats
    dsimp only
    exact mkFiniteVec_toArray _ _ _ _
  · unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed statsToUnitStats
    dsimp only
    exact mkFiniteVec_toArray _ _ _ _
  · intro i
    unfold R2A2CapSnapshot.toState R2A2CapSnapshot.ofWellFormed statsToUnitStats mapVectorToArray
    dsimp only
    by_cases hi : i < r2a2CapBankSize
    · have hiArr : i < (Vector.ofFn (fun j : Fin r2a2CapBankSize =>
          satMaturity (s.stats.unitAge[j.val]'(hUA.symm ▸ j.isLt)))).toArray.size := by
        rw [Vector.size_toArray]; exact hi
      have hiMap : i < ((Vector.ofFn (fun j : Fin r2a2CapBankSize =>
          satMaturity (s.stats.unitAge[j.val]'(hUA.symm ▸ j.isLt)))).toArray.map Fin.val).size := by
        rw [Array.size_map]; exact hiArr
      rw [Array.getElem?_eq_getElem hiMap, Array.getElem_map,
        Array.getElem?_eq_getElem (hUA.symm ▸ hi)]
      change min 400 ((Vector.ofFn (fun j : Fin r2a2CapBankSize =>
          satMaturity (s.stats.unitAge[j.val]'(hUA.symm ▸ j.isLt))))[i]'hi).val =
        min 400 (s.stats.unitAge[i]'(hUA.symm ▸ hi))
      rw [Vector.getElem_ofFn]
      exact min_400_satMaturity _
    · have hGe1 : ((Vector.ofFn (fun j : Fin r2a2CapBankSize =>
          satMaturity (s.stats.unitAge[j.val]'(hUA.symm ▸ j.isLt)))).toArray.map Fin.val).size ≤ i := by
        rw [Array.size_map, Vector.size_toArray]; omega
      have hGe2 : s.stats.unitAge.size ≤ i := by omega
      rw [Array.getElem?_eq_none hGe1, Array.getElem?_eq_none hGe2]
  · exact optionPrev_map_toRecord w s.prev hWf.prevWf

theorem R2A2CapSnapshot.ofState_wellFormed_some (w : Acorn.Wire.WireInterface)
    (s : WireState w) (hWf : WellFormedState w s) :
    ∃ snap, R2A2CapSnapshot.ofState w s = some snap ∧ StateEquiv w (snap.toState w) s :=
  ⟨R2A2CapSnapshot.ofWellFormed w s hWf,
    R2A2CapSnapshot.ofState_ofWellFormed w s hWf,
    R2A2CapSnapshot.toState_ofWellFormed_equiv w s hWf⟩

theorem R2A2CapSnapshot.ofWellFormed_stateEquiv (w : Acorn.Wire.WireInterface)
    (s1 s2 : WireState w) (hWf1 : WellFormedState w s1) (hWf2 : WellFormedState w s2)
    (hEq : StateEquiv w s1 s2) :
    R2A2CapSnapshot.ofWellFormed w s1 hWf1 = R2A2CapSnapshot.ofWellFormed w s2 hWf2 := by
  rcases hEq with
    ⟨_, _, hRng, hStep, hAcc, hSig, hSp, hHead, hFM, hFV, hRU, hSz1, hSz2, hAge, hPrev⟩
  have hUA1 : s1.stats.unitAge.size = r2a2CapBankSize := hWf1.unitAgeSize
  have hUA2 : s2.stats.unitAge.size = r2a2CapBankSize := hWf2.unitAgeSize
  have hStepSat : satMaturity s1.stepCount = satMaturity s2.stepCount := Fin.ext hStep
  have hAgeVec :
      (Vector.ofFn fun i : Fin r2a2CapBankSize =>
          satMaturity (s1.stats.unitAge[i.val]'(hUA1.symm ▸ i.isLt))) =
      (Vector.ofFn fun i : Fin r2a2CapBankSize =>
          satMaturity (s2.stats.unitAge[i.val]'(hUA2.symm ▸ i.isLt))) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    have hAi := hAge i
    have h1 : s1.stats.unitAge[i]?.getD 0 =
        s1.stats.unitAge[i]'(hUA1.symm ▸ hi) := by
      rw [Array.getElem?_eq_getElem (hUA1.symm ▸ hi)]; rfl
    have h2 : s2.stats.unitAge[i]?.getD 0 =
        s2.stats.unitAge[i]'(hUA2.symm ▸ hi) := by
      rw [Array.getElem?_eq_getElem (hUA2.symm ▸ hi)]; rfl
    rw [h1, h2] at hAi
    exact Fin.ext hAi
  have hOf1 := R2A2CapSnapshot.ofState_ofWellFormed w s1 hWf1
  have hOf2 := R2A2CapSnapshot.ofState_ofWellFormed w s2 hWf2
  apply Option.some.inj
  rw [← hOf1, ← hOf2]
  unfold R2A2CapSnapshot.ofState
  rw [hRng, hStepSat, hAcc, hSig, hSp, hHead, hPrev]
  have hStEq : statsOfUnitStats? s1.stats = statsOfUnitStats? s2.stats := by
    unfold statsOfUnitStats? agesToVector?
    rw [hFM, hFV, hRU]
    simp only [hUA1, hUA2, ↓reduceDIte, hAgeVec]
  rw [hStEq]

@[expose, noinline] def r2a2CapSnapshotInit (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    R2A2CapSnapshot w :=
  R2A2CapSnapshot.ofWellFormed w (r2a2CapWireFactory.init w seed) (r2a2CapWireInit_wellFormed w seed)

@[expose, noinline] def r2a2CapSnapshotStep (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × R2A2CapSnapshot w :=
  let st := snap.toState w
  let res := r2a2CapStep w st percept
  (res.1, R2A2CapSnapshot.ofWellFormed w res.2
    (r2a2CapStep_preserves_wellFormed w st percept (snap.toState_wellFormed w)))

theorem r2a2CapSnapshotInit_equiv (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    StateEquiv w ((r2a2CapSnapshotInit w seed).toState w) (r2a2CapWireFactory.init w seed) :=
  R2A2CapSnapshot.toState_ofWellFormed_equiv w (r2a2CapWireFactory.init w seed)
    (r2a2CapWireInit_wellFormed w seed)

theorem r2a2CapSnapshotInit_prev_none (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (r2a2CapSnapshotInit w seed).prev = none := by
  have hP : (r2a2CapWireFactory.init w seed).prev = none := by
    rw [r2a2CapWireFactory_init_eq]
    exact (AgentState.initial_sizes w (Config.forWire w) seed).2.1
  have hIso : (r2a2CapSnapshotInit w seed).prev.isSome = false :=
    (optionPrev_isSome w (r2a2CapWireFactory.init w seed).prev
      (r2a2CapWireInit_wellFormed w seed).prevWf).trans
      (congrArg Option.isSome hP)
  cases hV : (r2a2CapSnapshotInit w seed).prev with
  | none => rfl
  | some _ => rw [hV] at hIso; contradiction

theorem r2a2CapSnapshotInit_stepCount (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (r2a2CapSnapshotInit w seed).stepCount = ⟨0, by decide⟩ := by
  apply Fin.ext
  unfold r2a2CapSnapshotInit R2A2CapSnapshot.ofWellFormed
  dsimp only
  have hS : (r2a2CapWireFactory.init w seed).stepCount = 0 := by
    rw [r2a2CapWireFactory_init_eq]
    exact (AgentState.initial_sizes w (Config.forWire w) seed).1
  rw [hS]
  rfl

theorem r2a2CapSnapshotStep_legal (w : Acorn.Wire.WireInterface) (snap : R2A2CapSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (r2a2CapSnapshotStep w snap percept).1 :=
  r2a2CapStep_legal w (snap.toState w) percept

theorem r2a2CapSnapshotStep_prev_isSome (w : Acorn.Wire.WireInterface) (snap : R2A2CapSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapSnapshotStep w snap percept).2.prev.isSome = true := by
  have hS := r2a2CapStep_prev_isSome w (snap.toState w) percept
  have hIso := optionPrev_isSome w (r2a2CapStep w (snap.toState w) percept).2.prev
    (r2a2CapStep_preserves_wellFormed w (snap.toState w) percept (snap.toState_wellFormed w)).prevWf
  exact hIso.trans hS

theorem r2a2CapSnapshotStep_stepCount (w : Acorn.Wire.WireInterface) (snap : R2A2CapSnapshot w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapSnapshotStep w snap percept).2.stepCount = satMaturity (snap.stepCount.val + 1) := by
  apply Fin.ext
  unfold r2a2CapSnapshotStep R2A2CapSnapshot.ofWellFormed
  dsimp only
  have hS := r2a2CapStep_stepCount w (snap.toState w) percept
  change (satMaturity (r2a2CapStep w (snap.toState w) percept).2.stepCount).val = _
  rw [hS]
  rfl

theorem r2a2CapSnapshotStep_equiv (w : Acorn.Wire.WireInterface) (snap : R2A2CapSnapshot w)
    (s : WireState w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hEq : StateEquiv w (snap.toState w) s) :
    (r2a2CapSnapshotStep w snap percept).1 = (r2a2CapWireFactory.step w s percept).1 ∧
    StateEquiv w ((r2a2CapSnapshotStep w snap percept).2.toState w)
      (r2a2CapWireFactory.step w s percept).2 := by
  rw [r2a2CapWireFactory_step_eq]
  have hStep := r2a2CapStep_respects_stateEquiv w (snap.toState w) s percept hEq
  have hSnapEq := R2A2CapSnapshot.toState_ofWellFormed_equiv w
    (r2a2CapStep w (snap.toState w) percept).2
    (r2a2CapStep_preserves_wellFormed w (snap.toState w) percept (snap.toState_wellFormed w))
  refine ⟨hStep.1, ?_⟩
  rcases hSnapEq with ⟨a1, _, a3, a4, a5, a5s, a6, a7, a8, a9, a10, a11, _, a13, a14⟩
  rcases hStep.2 with ⟨_, b2, b3, b4, b5, b5s, b6, b7, b8, b9, b10, _, b12, b13, b14⟩
  exact ⟨a1, b2, a3.trans b3, a4.trans b4, a5.trans b5, a5s.trans b5s, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10, a11, b12, fun i => (a13 i).trans (b13 i),
    a14.trans b14⟩


end Acorn.R2A2Cap
