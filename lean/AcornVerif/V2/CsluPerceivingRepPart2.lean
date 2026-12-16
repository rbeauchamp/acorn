module

public import AcornVerif.V2.CsluPerceivingRepPart1
public import AcornVerif.V2.CsluZeroObsPart1a1

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite)
open AcornVerif.Intent.CsluImplementation.Internal (narrow_finite_and_error
  ulp32_le_of_abs_le_zpow)

def percPool1Support (pu : Nat) : Bool := percSupport ((pu * 5 + 3) % 64)

theorem percPool1Support_iff (pu : Nat) (hpu : pu < 32) :
    percPool1Support pu = true ↔ pu = 6 ∨ pu = 9 ∨ pu = 19 ∨ pu = 22 := by
  unfold percPool1Support percSupport
  revert pu; decide

theorem percPool1_ch_6 : (6 * 5 + 3) % 64 = 33 := rfl
theorem percPool1_ch_9 : (9 * 5 + 3) % 64 = 48 := rfl
theorem percPool1_ch_19 : (19 * 5 + 3) % 64 = 34 := rfl
theorem percPool1_ch_22 : (22 * 5 + 3) % 64 = 49 := rfl


theorem dotWide_general_sum_approx (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hCnt : count ≤ 64)
    (hInitF : init64.Finite) (hInitB : |numerical64 init64| ≤ 10)
    (hWsF : ∀ i, i < count → (getB32 ws (base + i)).Finite ∧
      |numerical32 (getB32 ws (base + i))| ≤ 1)
    (hXsF : ∀ i, i < count → (getB32 xs i).Finite ∧ |numerical32 (getB32 xs i)| ≤ 1) :
    let out := (Acorn.Cslu.dotWideCosted ws xs count base init64).val
    out.Finite ∧
    |numerical64 out - (numerical64 init64 +
      ∑ i ∈ Finset.range count,
        numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
      (count : ℚ) * (1 / 10000000) := by
  unfold Acorn.Cslu.dotWideCosted foldNatCosted
  have hLoop : ∀ rem start (acc : Binary64), start + rem = count → acc.Finite →
      |numerical64 acc - (numerical64 init64 +
        ∑ i ∈ Finset.range start,
          numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
        (start : ℚ) * (1 / 10000000) →
      let out := (foldNatRecCosted rem start acc fun s i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then s
          else s.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val
      out.Finite ∧
      |numerical64 out - (numerical64 init64 +
        ∑ i ∈ Finset.range count,
          numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i))| ≤
        (count : ℚ) * (1 / 10000000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum hAF hAB
      have hE : start = count := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨hAF, hAB⟩
    | succ rem ih =>
      intro start acc hSum hAF hAB
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < count := by omega
      have hW := hWsF start hStLt
      have hX := hXsF start hStLt
      by_cases hZ : (getB32 ws (base + start) == .zero || getB32 xs start == .zero) = true
      · rw [ite_eq_left hZ]
        have hProd0 : numerical32 (getB32 ws (base + start)) *
            numerical32 (getB32 xs start) = 0 := by
          rcases Bool.or_eq_true_iff.mp hZ with h1 | h2
          · rw [beq_iff_eq.mp h1, b32_zero_num, zero_mul]
          · rw [beq_iff_eq.mp h2, b32_zero_num, mul_zero]
        refine ih (start + 1) acc (by omega) hAF ?_
        rw [Finset.sum_range_succ, hProd0, add_zero, Nat.cast_add, Nat.cast_one]
        linarith [hAB]
      · rw [ite_eq_right hZ]
        have hSumLe : |∑ i ∈ Finset.range start,
            numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| ≤ 64 := by
          calc |∑ i ∈ Finset.range start, _|
              ≤ ∑ i ∈ Finset.range start,
                  |numerical32 (getB32 ws (base + i)) * numerical32 (getB32 xs i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.range start, (1 : ℚ) :=
                Finset.sum_le_sum fun i hi => by
                  have hiLt : i < count := lt_trans (Finset.mem_range.mp hi) hStLt
                  rw [abs_mul]
                  nlinarith [(hWsF i hiLt).2, (hXsF i hiLt).2,
                    abs_nonneg (numerical32 (getB32 ws (base + i)))]
            _ = (start : ℚ) := by simp
            _ ≤ 64 := by exact_mod_cast (show start ≤ 64 by omega)
        have hAccLe : |numerical64 acc| ≤ 80 := by
          have h1 := abs_le.mp hAB; have h2 := abs_le.mp hInitB; have h3 := abs_le.mp hSumLe
          have hS64 : (start : ℚ) ≤ 64 := by exact_mod_cast (show start ≤ 64 by omega)
          rw [abs_le]; constructor <;> nlinarith
        have hM := binary64_mul_finite_error (Conversion.widen (getB32 ws (base + start)))
          (Conversion.widen (getB32 xs start)) (Conversion.widen_finite _ hW.1)
          (Conversion.widen_finite _ hX.1) (by
            rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1, abs_mul]
            nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))])
        set pr := (Conversion.widen (getB32 ws (base + start))).mul
          (Conversion.widen (getB32 xs start))
        have hPrE : |numerical64 pr -
            numerical32 (getB32 ws (base + start)) * numerical32 (getB32 xs start)| ≤
            1 / 10 ^ 10 := by
          have h1 := hM.2
          rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h1
          linarith
        have hPrB : |numerical64 pr| ≤ 2 := by
          have h1 := abs_le.mp hPrE
          have hP : |numerical32 (getB32 ws (base + start)) *
              numerical32 (getB32 xs start)| ≤ 1 := by
            rw [abs_mul]
            nlinarith [hW.2, hX.2, abs_nonneg (numerical32 (getB32 ws (base + start)))]
          have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
        have hA := binary64_add_finite_error acc pr hAF hM.1 (by
          have := abs_le.mp hAccLe; have := abs_le.mp hPrB; rw [abs_le]; constructor <;> linarith)
        refine ih (start + 1) (acc.add pr) (by omega) hA.1 ?_
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hAB; have h3 := abs_le.mp hPrE
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact hLoop count 0 init64 (by omega) hInitF (by simp)

theorem dotWide_zero_xs_exact (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hXs : ∀ i, i < count → getB32 xs i = .zero) :
    (Acorn.Cslu.dotWideCosted ws xs count base init64).val = init64 := by
  unfold Acorn.Cslu.dotWideCosted foldNatCosted
  have hLoop : ∀ rem start, start + rem = count →
      (foldNatRecCosted rem start init64 fun s i =>
        let wi := getB32 ws (base + i)
        let xi := getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then s
          else s.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val = init64 := by
    intro rem; induction rem with
    | zero => intro start _; unfold foldNatRecCosted; rw [CostedWith.op_val]
    | succ rem ih =>
      intro start hSum
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hZ : (getB32 ws (base + start) == .zero || getB32 xs start == .zero) = true := by
        rw [hXs start (by omega)]; simp
      rw [ite_eq_left hZ]
      exact ih (start + 1) (by omega)
  exact hLoop count 0 (by omega)

theorem forwardBankCslu_get {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32) (hBSz : state.cfg.baseCfg.bankSize = 64)
    (u : Nat) (hu : u < 64) :
    let out := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state obs hNext).val
    (getB32 out.1 u, getB32 out.2.1 u, getB32 out.2.2 u) =
      if u < 32 then
        (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
          state.cfg state.sparse obs u).val
      else
        (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
          state.cross obs hNext u).val := by
  unfold Acorn.Cslu.forwardBankCsluCosted foldNatCosted
  dsimp only
  rw [hBSz]
  let hStepFn := fun (k : Nat) =>
    if k < 32 then
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse obs k).val
    else
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
        state.cross obs hNext k).val
  have hLoop : ∀ rem start (acc : Array Binary32 × Array Binary32 × Array Binary32),
      start + rem = 64 →
      acc.1.size = start → acc.2.1.size = start → acc.2.2.size = start →
      (∀ k, k < start → (getB32 acc.1 k, getB32 acc.2.1 k, getB32 acc.2.2 k) = hStepFn k) →
      let out := (foldNatRecCosted rem start acc fun (fs, ps, qs) k =>
        CostedWith.bind
          (CostedWith.ite (decide (k < 64 / 2))
            (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
              state.sparse obs k)
            (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
              state.sparse state.cross obs hNext k))
          fun (f, p, q) =>
            CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)).val
      (getB32 out.1 u, getB32 out.2.1 u, getB32 out.2.2 u) = hStepFn u := by
    intro rem; induction rem with
    | zero =>
      intro start acc hSum _ _ _ hPre
      have hE : start = 64 := by omega
      subst hE; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact hPre u hu
    | succ rem ih =>
      intro start acc hSum hS1 hS2 hS3 hPre
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      dsimp only
      set stepRes := (CostedWith.ite (decide (start < 64 / 2) = true)
        (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
          state.sparse obs start)
        (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg
          state.sparse state.cross obs hNext start)).val
      have hStepEq : stepRes = hStepFn start := by
        dsimp only [stepRes, hStepFn]
        rw [CostedWith.ite_val]
        by_cases hLt : start < 32
        · rw [ite_eq_left (by simp; omega), ite_eq_left hLt]
        · rw [ite_eq_right (by simp; omega), ite_eq_right hLt]
      change (let out := (foldNatRecCosted rem (start + 1)
          (acc.1.push stepRes.1, acc.2.1.push stepRes.2.1, acc.2.2.push stepRes.2.2) _).val
        (getB32 out.1 u, getB32 out.2.1 u, getB32 out.2.2 u) = hStepFn u)
      rw [hStepEq]
      refine ih (start + 1) _ (by omega)
        (by rw [Array.size_push, hS1]) (by rw [Array.size_push, hS2])
        (by rw [Array.size_push, hS3]) (fun k hk => ?_)
      by_cases hLt : k < start
      · have hG : ∀ (a : Array Binary32) (v : Binary32), a.size = start →
            getB32 (a.push v) k = getB32 a k := fun a v hSz => by
          unfold getB32
          rw [dite_eq_left (by rw [Array.size_push, hSz]; omega),
            dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
        rw [hG acc.1 _ hS1, hG acc.2.1 _ hS2, hG acc.2.2 _ hS3]
        exact hPre k hLt
      · have hEq : k = start := by omega
        subst hEq
        have hG : ∀ (a : Array Binary32) (v : Binary32), a.size = k →
            getB32 (a.push v) k = v := fun a v hSz => by
          unfold getB32
          rw [dite_eq_left (by rw [Array.size_push, hSz]; omega)]
          simp [Array.getElem_push, hSz]
        rw [hG acc.1 _ hS1, hG acc.2.1 _ hS2, hG acc.2.2 _ hS3]
  exact hLoop 64 0 (Array.mkEmpty 64, Array.mkEmpty 64, Array.mkEmpty 64)
    rfl rfl rfl rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))

theorem pool0_fold_perc_bound (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32)
    (u : Nat) (hu : u < 32)
    (hValW : ∀ k, k < 256 → (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100)
    (uLim : ℚ) (_huLim0 : 0 ≤ uLim) (huLimHi : uLim ≤ 1 / 50)
    (hVB : (getB32 sp.valB u).Finite ∧ |numerical32 (getB32 sp.valB u)| ≤ uLim ∧
      (uLim = 0 → getB32 sp.valB u = .zero))
    (hGB : (getB32 sp.gateB u).Finite ∧ |numerical32 (getB32 sp.gateB u)| ≤ uLim ∧
      (uLim = 0 → getB32 sp.gateB u = .zero)) :
    let p0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.valB u))
    let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.gateB u))
    let out := (foldNatCosted 8 (p0, q0) fun (ps, qs) k =>
      let idxP := (u * 17 + k * 5) % 64
      let idxQ := (u * 17 + (8 + k) * 5) % 64
      let xp := getB32 obs idxP
      let xq := getB32 obs idxQ
      let ps' :=
        if xp == .zero then ps
        else ps.add ((Conversion.widen (getB32 sp.valW (u * 8 + k))).mul (Conversion.widen xp))
      let qs' :=
        if xq == .zero then qs
        else qs.add ((Conversion.widen (getB32 sp.gateW (u * 8 + k))).mul (Conversion.widen xq))
      CostedWith.op .sparseForward (ps', qs')).val
    out.1.Finite ∧ |numerical64 out.1| ≤ (percPCnt u : ℚ) * (1927 / 10000) + uLim ∧
    (percPCnt u = 0 → uLim = 0 → out.1 = PortableTrig.zero64) ∧
    out.2.Finite ∧ |numerical64 out.2| ≤ (percQCnt u : ℚ) * (1927 / 10000) + uLim ∧
    (percQCnt u = 0 → uLim = 0 → out.2 = PortableTrig.zero64) := by
  unfold foldNatCosted
  have hStep : ∀ (ws : Array Binary32) (hW : ∀ k, k < 256 → (getB32 ws k).Finite ∧
      |numerical32 (getB32 ws k)| ≤ 1 / 4) (s : Binary64) (hits : Nat) (idx baseK : Nat),
      baseK < 256 → hits < 2 → s.Finite → |numerical64 s| ≤ (hits : ℚ) * (1927 / 10000) + uLim →
      (hits = 0 → uLim = 0 → s = PortableTrig.zero64) →
      let x := getB32 obs idx
      let nxt := if x == .zero then s
        else s.add ((Conversion.widen (getB32 ws baseK)).mul (Conversion.widen x))
      let h1 := hits + if percSupport idx then 1 else 0
      nxt.Finite ∧ |numerical64 nxt| ≤ (h1 : ℚ) * (1927 / 10000) + uLim ∧
      (h1 = 0 → uLim = 0 → nxt = PortableTrig.zero64) := by
    intro ws hW s hits idx baseK hBK hH2 hSF hSB hSZ
    dsimp only
    by_cases hSup : percSupport idx = true
    · have h1Eq : (hits + if percSupport idx = true then 1 else 0 : Nat) = hits + 1 := by
        rw [ite_eq_left hSup]
      by_cases hxZ : (getB32 obs idx == .zero) = true
      · rw [ite_eq_left hxZ, h1Eq]
        refine ⟨hSF, ?_, fun h => absurd h (by omega)⟩
        rw [Nat.cast_add, Nat.cast_one]; linarith [hSB]
      · rw [ite_eq_right hxZ, h1Eq]
        have hWi := hW baseK hBK; have hXi := hObs idx
        have hM := binary64_mul_finite_error (Conversion.widen (getB32 ws baseK))
          (Conversion.widen (getB32 obs idx)) (Conversion.widen_finite _ hWi.1)
          (Conversion.widen_finite _ hXi.1) (by
            rw [numerical_widen_exact _ hWi.1, numerical_widen_exact _ hXi.1, abs_mul]
            nlinarith [hWi.2, hXi.2.2, abs_nonneg (numerical32 (getB32 ws baseK))])
        set pr := (Conversion.widen (getB32 ws baseK)).mul (Conversion.widen (getB32 obs idx))
        have hPrB : |numerical64 pr| ≤ 1926 / 10000 := by
          have h1 := abs_le.mp hM.2
          rw [numerical_widen_exact _ hWi.1, numerical_widen_exact _ hXi.1] at h1
          have hP : |numerical32 (getB32 ws baseK) * numerical32 (getB32 obs idx)| ≤
              1925 / 10000 := by
            rw [abs_mul]
            nlinarith [hWi.2, hXi.2.2, abs_nonneg (numerical32 (getB32 ws baseK))]
          have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
        have hSLe : |numerical64 s| ≤ 1 := by
          have hHits1 : (hits : ℚ) ≤ 1 := by exact_mod_cast (show hits ≤ 1 by omega)
          linarith
        have hA := binary64_add_finite_error s pr hSF hM.1 (by
          have := abs_le.mp hSLe; have := abs_le.mp hPrB; rw [abs_le]; constructor <;> linarith)
        refine ⟨hA.1, ?_, fun h => absurd h (by omega)⟩
        have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hSB; have h3 := abs_le.mp hPrB
        rw [Nat.cast_add, Nat.cast_one, abs_le]; constructor <;> linarith
    · have hSupF : percSupport idx = false := Bool.eq_false_iff.mpr hSup
      have h1Eq : (hits + if percSupport idx = true then 1 else 0 : Nat) = hits := by
        rw [ite_eq_right hSup]; omega
      have hXZ : (getB32 obs idx == .zero) = true := by
        rw [(hObs idx).2.1 hSupF]; rfl
      rw [ite_eq_left hXZ, h1Eq]
      exact ⟨hSF, hSB, hSZ⟩
  have hLoop : ∀ rem k (acc : Binary64 × Binary64) (pH qH : Nat), k + rem = 8 →
      pH + ((List.range rem).filter fun j =>
        percSupport ((u * 17 + (k + j) * 5) % 64)).length = percPCnt u →
      qH + ((List.range rem).filter fun j =>
        percSupport ((u * 17 + (8 + (k + j)) * 5) % 64)).length = percQCnt u →
      acc.1.Finite → |numerical64 acc.1| ≤ (pH : ℚ) * (1927 / 10000) + uLim →
      (pH = 0 → uLim = 0 → acc.1 = PortableTrig.zero64) →
      acc.2.Finite → |numerical64 acc.2| ≤ (qH : ℚ) * (1927 / 10000) + uLim →
      (qH = 0 → uLim = 0 → acc.2 = PortableTrig.zero64) →
      let out := (foldNatRecCosted rem k acc fun (ps, qs) j =>
        let idxP := (u * 17 + j * 5) % 64
        let idxQ := (u * 17 + (8 + j) * 5) % 64
        let xp := getB32 obs idxP
        let xq := getB32 obs idxQ
        let ps' :=
          if xp == .zero then ps
          else ps.add ((Conversion.widen (getB32 sp.valW (u * 8 + j))).mul (Conversion.widen xp))
        let qs' :=
          if xq == .zero then qs
          else qs.add ((Conversion.widen (getB32 sp.gateW (u * 8 + j))).mul (Conversion.widen xq))
        CostedWith.op .sparseForward (ps', qs')).val
      out.1.Finite ∧ |numerical64 out.1| ≤ (percPCnt u : ℚ) * (1927 / 10000) + uLim ∧
      (percPCnt u = 0 → uLim = 0 → out.1 = PortableTrig.zero64) ∧
      out.2.Finite ∧ |numerical64 out.2| ≤ (percQCnt u : ℚ) * (1927 / 10000) + uLim ∧
      (percQCnt u = 0 → uLim = 0 → out.2 = PortableTrig.zero64) := by
    intro rem; induction rem with
    | zero =>
      intro k acc pH qH _ hP hQ hPF hPB hPZ hQF hQB hQZ
      unfold foldNatRecCosted; rw [CostedWith.op_val]
      simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero] at hP hQ
      rw [← hP, ← hQ]
      exact ⟨hPF, hPB, hPZ, hQF, hQB, hQZ⟩
    | succ rem ih =>
      intro k acc pH qH hSum hP hQ hPF hPB hPZ hQF hQB hQZ
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hSplit : ∀ (f : Nat → Bool),
          ((List.range (rem + 1)).filter f).length =
            (if f 0 then 1 else 0) + ((List.range rem).filter fun j => f (j + 1)).length := by
        intro f
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
        cases hF0 : f 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.length_map]; rfl
        · simp only [↓reduceIte, List.length_cons, List.length_map, Function.comp_def]
          exact Nat.add_comm _ 1
      have hPS := hSplit (fun j => percSupport ((u * 17 + (k + j) * 5) % 64))
      have hQS := hSplit (fun j => percSupport ((u * 17 + (8 + (k + j)) * 5) % 64))
      have hPLe := percPCnt_le_two (by omega : u < 64)
      have hQLe := percQCnt_le_two (by omega : u < 64)
      have hP1Eq : ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (k + (j + 1)) * 5) % 64)) =
          ((List.range rem).filter fun j =>
            percSupport ((u * 17 + (k + 1 + j) * 5) % 64)) := by
        congr 1; funext j; congr 3; omega
      have hQ1Eq : ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (8 + (k + (j + 1))) * 5) % 64)) =
          ((List.range rem).filter fun j =>
            percSupport ((u * 17 + (8 + (k + 1 + j)) * 5) % 64)) := by
        congr 1; funext j; congr 3; omega
      rw [hP1Eq] at hPS; rw [hQ1Eq] at hQS
      have hPHLt : pH < 2 ∨ percSupport ((u * 17 + k * 5) % 64) = false := by
        by_cases h : percSupport ((u * 17 + k * 5) % 64) = true
        · left; simp only [Nat.add_zero, h, ↓reduceIte] at hPS; omega
        · right; exact Bool.eq_false_iff.mpr h
      have hQHLt : qH < 2 ∨ percSupport ((u * 17 + (8 + k) * 5) % 64) = false := by
        by_cases h : percSupport ((u * 17 + (8 + k) * 5) % 64) = true
        · left; simp only [Nat.add_zero, h, ↓reduceIte] at hQS; omega
        · right; exact Bool.eq_false_iff.mpr h
      have hPNext :
          let xp := getB32 obs ((u * 17 + k * 5) % 64)
          let ps' := if xp == .zero then acc.1
            else acc.1.add ((Conversion.widen (getB32 sp.valW (u * 8 + k))).mul
              (Conversion.widen xp))
          let pH' := pH + if percSupport ((u * 17 + k * 5) % 64) then 1 else 0
          ps'.Finite ∧ |numerical64 ps'| ≤ (pH' : ℚ) * (1927 / 10000) + uLim ∧
          (pH' = 0 → uLim = 0 → ps' = PortableTrig.zero64) := by
        rcases hPHLt with hLt | hF
        · exact hStep sp.valW hValW acc.1 pH ((u * 17 + k * 5) % 64) (u * 8 + k)
            (by omega) hLt hPF hPB hPZ
        · dsimp only
          have hXZ : (getB32 obs ((u * 17 + k * 5) % 64) == .zero) = true := by
            rw [(hObs _).2.1 hF]; rfl
          rw [ite_eq_left hXZ, hF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ⟨hPF, hPB, hPZ⟩
      have hQNext :
          let xq := getB32 obs ((u * 17 + (8 + k) * 5) % 64)
          let qs' := if xq == .zero then acc.2
            else acc.2.add ((Conversion.widen (getB32 sp.gateW (u * 8 + k))).mul
              (Conversion.widen xq))
          let qH' := qH + if percSupport ((u * 17 + (8 + k) * 5) % 64) then 1 else 0
          qs'.Finite ∧ |numerical64 qs'| ≤ (qH' : ℚ) * (1927 / 10000) + uLim ∧
          (qH' = 0 → uLim = 0 → qs' = PortableTrig.zero64) := by
        rcases hQHLt with hLt | hF
        · exact hStep sp.gateW (fun k _ => hGateW k) acc.2 qH ((u * 17 + (8 + k) * 5) % 64)
            (u * 8 + k) (by omega) hLt hQF hQB hQZ
        · dsimp only
          have hXZ : (getB32 obs ((u * 17 + (8 + k) * 5) % 64) == .zero) = true := by
            rw [(hObs _).2.1 hF]; rfl
          rw [ite_eq_left hXZ, hF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ⟨hQF, hQB, hQZ⟩
      exact ih (k + 1) _ (pH + if percSupport ((u * 17 + k * 5) % 64) then 1 else 0)
        (qH + if percSupport ((u * 17 + (8 + k) * 5) % 64) then 1 else 0) (by omega)
        (by simp only [Nat.add_zero] at hPS; omega) (by simp only [Nat.add_zero] at hQS; omega)
        hPNext.1 hPNext.2.1 hPNext.2.2 hQNext.1 hQNext.2.1 hQNext.2.2
  have hP0F : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.valB u))).Finite := by
    rw [admitCsluOp_default, admit32_of_finite _ hVB.1]; exact Conversion.widen_finite _ hVB.1
  have hQ0F : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.gateB u))).Finite := by
    rw [admitCsluOp_default, admit32_of_finite _ hGB.1]; exact Conversion.widen_finite _ hGB.1
  refine hLoop 8 0 _ 0 0 rfl (by unfold percPCnt; simp) (by unfold percQCnt; simp) hP0F ?_ ?_
    hQ0F ?_ ?_
  · rw [admitCsluOp_default, admit32_of_finite _ hVB.1, numerical_widen_exact _ hVB.1]
    simp only [Nat.cast_zero, zero_mul, zero_add]; exact hVB.2.1
  · intro _ hU0
    rw [hVB.2.2 hU0]
    change Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero) =
      PortableTrig.zero64
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  · simp only [admitCsluOp_default, admit32_of_finite _ hGB.1, numerical_widen_exact _ hGB.1]
    simp only [Nat.cast_zero, zero_mul, zero_add]; exact hGB.2.1
  · intro _ hU0
    rw [hGB.2.2 hU0]
    change Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero) =
      PortableTrig.zero64
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide


end AcornVerif.V2.CsluPerceiving
