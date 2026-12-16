module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep5

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingStep4

private theorem pool0_fold_step1 (obs : Array Binary32) (u start : Nat) (hu : u < 32)
    (hStLt : start < 8)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100)
    (a : Binary64) (ws : Array Binary32) (bVal : ℚ) (kOff : Nat)
    (haF : a.Finite) (hbB : |bVal| ≤ 1 / 50)
    (hWs : ∀ k, k < 256 → (getB32 ws k).Finite ∧ |numerical32 (getB32 ws k)| ≤ 1 / 4)
    (haE : |numerical64 a - (bVal + ∑ k ∈ Finset.range start,
      numerical32 (getB32 ws (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64)))| ≤
      start * (1 / 1000000)) :
    let x := getB32 obs ((u * 17 + (kOff + start) * 5) % 64)
    let a' := if x == .zero then a
      else a.add ((Conversion.widen (getB32 ws (u * 8 + start))).mul (Conversion.widen x))
    a'.Finite ∧ |numerical64 a' - (bVal + ∑ k ∈ Finset.range (start + 1),
      numerical32 (getB32 ws (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64)))| ≤
      (start + 1 : Nat) * (1 / 1000000) := by
  dsimp only
  rw [Finset.sum_range_succ]
  by_cases hXZ : getB32 obs ((u * 17 + (kOff + start) * 5) % 64) = .zero
  · rw [hXZ]; simp only [beq_self_eq_true, ↓reduceIte, b32_zero_num, mul_zero, add_zero]
    exact ⟨haF, haE.trans (by push_cast; linarith)⟩
  · have hB : (getB32 obs ((u * 17 + (kOff + start) * 5) % 64) == .zero) = false :=
      beq_false_of_ne hXZ
    rw [ite_eq_right (by rw [hB]; exact Bool.false_ne_true)]
    have hW := hWs (u * 8 + start) (by omega)
    have hX := hObs ((u * 17 + (kOff + start) * 5) % 64)
    have hAB : |numerical64 a| ≤ 8 := by
      have hSB : |∑ k ∈ Finset.range start, numerical32 (getB32 ws (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64))| ≤ start := by
        calc |∑ k ∈ Finset.range start, _|
            ≤ ∑ k ∈ Finset.range start, |numerical32 (getB32 ws (u * 8 + k)) *
                numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range start, (1 / 4 : ℚ) := Finset.sum_le_sum fun k hk => by
              rw [abs_mul]
              have hkL : k < start := Finset.mem_range.mp hk
              have h1 := (hWs (u * 8 + k) (by omega)).2
              have h2 := (hObs ((u * 17 + (kOff + k) * 5) % 64)).2.2
              nlinarith [h1, h2, abs_nonneg (numerical32 (getB32 ws (u * 8 + k)))]
          _ ≤ start := by simp; have : (0 : ℚ) ≤ start := Nat.cast_nonneg _; linarith
      have h1 := abs_le.mp haE; have h2 := abs_le.mp hbB; have h3 := abs_le.mp hSB
      have hStLe : start ≤ 7 := by omega
      have hStQ : (start : ℚ) ≤ 7 := Nat.cast_le.mpr hStLe
      rw [abs_le]; constructor <;> linarith
    have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hW.1)
      (Conversion.widen_finite _ hX.1) (by
        rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1, abs_mul]
        nlinarith [hW.2, hX.2.2, abs_nonneg (numerical32 (getB32 ws (u * 8 + start)))])
    have hMB : |numerical64 ((Conversion.widen (getB32 ws (u * 8 + start))).mul
        (Conversion.widen (getB32 obs ((u * 17 + (kOff + start) * 5) % 64))))| ≤ 1 := by
      have h1 := abs_le.mp hM.2
      rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h1
      have hP : |numerical32 (getB32 ws (u * 8 + start)) *
          numerical32 (getB32 obs ((u * 17 + (kOff + start) * 5) % 64))| ≤ 1 / 4 := by
        rw [abs_mul]
        nlinarith [hW.2, hX.2.2, abs_nonneg (numerical32 (getB32 ws (u * 8 + start)))]
      have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
    have hA := binary64_add_finite_error _ _ haF hM.1 (by
      exact (abs_add_le _ _).trans (by linarith))
    refine ⟨hA.1, ?_⟩
    have h1 := abs_le.mp hA.2; have h2 := abs_le.mp hM.2
    rw [numerical_widen_exact _ hW.1, numerical_widen_exact _ hX.1] at h2
    have h3 := abs_le.mp haE
    push_cast; rw [abs_le]; constructor <;> linarith

private theorem pool0_fold_loop (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32)
    (u : Nat) (hu : u < 32)
    (hValW : ∀ k, k < 256 → (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, k < 256 → (getB32 sp.gateW k).Finite ∧
      |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hValB : (getB32 sp.valB u).Finite ∧ |numerical32 (getB32 sp.valB u)| ≤ 1 / 50)
    (hGateB : (getB32 sp.gateB u).Finite ∧ |numerical32 (getB32 sp.gateB u)| ≤ 1 / 50)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100)
    (f : Binary64 × Binary64 → Nat → Binary64 × Binary64)
    (hf : ∀ (ps qs : Binary64) (k : Nat), f (ps, qs) k =
      (let idxP := (u * 17 + k * 5) % 64
       let idxQ := (u * 17 + (8 + k) * 5) % 64
       let xp := getB32 obs idxP
       let xq := getB32 obs idxQ
       let ps' := if xp == .zero then ps
         else ps.add ((Conversion.widen (getB32 sp.valW (u * 8 + k))).mul (Conversion.widen xp))
       let qs' := if xq == .zero then qs
         else qs.add ((Conversion.widen (getB32 sp.gateW (u * 8 + k))).mul (Conversion.widen xq))
       (ps', qs'))) :
    ∀ rem start (acc : Binary64 × Binary64), start + rem = 8 →
      acc.1.Finite → acc.2.Finite →
      |numerical64 acc.1 - (numerical32 (getB32 sp.valB u) + ∑ k ∈ Finset.range start,
        numerical32 (getB32 sp.valW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + k * 5) % 64)))| ≤ start * (1 / 1000000) →
      |numerical64 acc.2 - (numerical32 (getB32 sp.gateB u) + ∑ k ∈ Finset.range start,
        numerical32 (getB32 sp.gateW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))| ≤ start * (1 / 1000000) →
      let out := foldNatRec rem start acc f
      out.1.Finite ∧ out.2.Finite ∧
      |numerical64 out.1 - (numerical32 (getB32 sp.valB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.valW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + k * 5) % 64)))| ≤ 8 * (1 / 1000000) ∧
      |numerical64 out.2 - (numerical32 (getB32 sp.gateB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.gateW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))| ≤ 8 * (1 / 1000000) := by
  intro rem; induction rem with
  | zero =>
    intro start acc hS h1F h2F h1E h2E
    have hEq : start = 8 := by omega
    subst hEq; exact ⟨h1F, h2F, h1E, h2E⟩
  | succ rem ih =>
    intro start acc hS h1F h2F h1E h2E
    unfold foldNatRec; rw [hf acc.1 acc.2 start]
    have hStLt : start < 8 := by omega
    have hS1 := pool0_fold_step1 obs u start hu hStLt hObs acc.1 sp.valW
      (numerical32 (getB32 sp.valB u)) 0 h1F hValB.2 hValW
      (by simpa only [Nat.zero_add] using h1E)
    have hS2 := pool0_fold_step1 obs u start hu hStLt hObs acc.2 sp.gateW
      (numerical32 (getB32 sp.gateB u)) 8 h2F hGateB.2 hGateW h2E
    exact ih (start + 1) _ (by omega) (by simpa only [Nat.zero_add] using hS1.1) hS2.1
      (by simpa only [Nat.zero_add] using hS1.2) hS2.2

theorem pool0_fold_sum_approx (sp : Acorn.R2A2Cap.SparseParams) (obs : Array Binary32)
    (u : Nat) (hu : u < 32)
    (hValW : ∀ k, k < 256 → (getB32 sp.valW k).Finite ∧ |numerical32 (getB32 sp.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, k < 256 → (getB32 sp.gateW k).Finite ∧
      |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4)
    (hValB : (getB32 sp.valB u).Finite ∧ |numerical32 (getB32 sp.valB u)| ≤ 1 / 50)
    (hGateB : (getB32 sp.gateB u).Finite ∧ |numerical32 (getB32 sp.gateB u)| ≤ 1 / 50)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100) :
    let res := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) sp obs u).val
    let sP : ℚ := ∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.valW (u * 8 + k)) * numerical32 (getB32 obs ((u * 17 + k * 5) % 64))
    let sQ : ℚ := ∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.gateW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64))
    res.2.1.Finite ∧ res.2.2.Finite ∧
    |sP| ≤ 39 / 100 ∧ |sQ| ≤ 39 / 100 ∧
    |numerical32 res.2.1 - (numerical32 (getB32 sp.valB u) + sP)| ≤ 2 / 100000 ∧
    |numerical32 res.2.2 - (numerical32 (getB32 sp.gateB u) + sQ)| ≤ 2 / 100000 ∧
    res.1 = sparseUnit32 (unitKindOf u) res.2.1 res.2.2 := by
  dsimp only
  have hBoundS : ∀ (ws : Array Binary32) (kOff : Nat),
      (∀ k, k < 256 → (getB32 ws k).Finite ∧ |numerical32 (getB32 ws k)| ≤ 1 / 4) →
      ((List.range 8).filter fun k => percSupport ((u * 17 + (kOff + k) * 5) % 64)).length ≤ 2 →
      |∑ k ∈ Finset.range 8,
        numerical32 (getB32 ws (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64))| ≤ 39 / 100 := by
    intro ws kOff hWs hCnt
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8, |numerical32 (getB32 ws (u * 8 + k)) *
            numerical32 (getB32 obs ((u * 17 + (kOff + k) * 5) % 64))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8,
            (if percSupport ((u * 17 + (kOff + k) * 5) % 64) then (1 / 4) * (77 / 100) else 0) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 : k < 8 := Finset.mem_range.mp hk
            by_cases hS : percSupport ((u * 17 + (kOff + k) * 5) % 64) = true
            · rw [ite_eq_left hS, abs_mul]
              exact mul_le_mul (hWs (u * 8 + k) (by omega)).2 (hObs _).2.2 (abs_nonneg _)
                (by norm_num)
            · have hSf : percSupport ((u * 17 + (kOff + k) * 5) % 64) = false :=
                Bool.eq_false_iff.mpr hS
              rw [ite_eq_right hS, (hObs _).2.1 hSf, b32_zero_num, mul_zero, abs_zero]
      _ = ((Finset.range 8).filter fun k =>
            percSupport ((u * 17 + (kOff + k) * 5) % 64) = true).card * ((1 / 4) * (77 / 100)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 39 / 100 := by
          have hCard : ((Finset.range 8).filter fun k =>
              percSupport ((u * 17 + (kOff + k) * 5) % 64) = true).card =
              ((List.range 8).filter fun k =>
                percSupport ((u * 17 + (kOff + k) * 5) % 64)).length := by
            have hEqR : Finset.range 8 = (List.range 8).toFinset := by
              ext x; simp [Finset.mem_range, List.mem_range]
            rw [hEqR, ← List.toFinset_filter]
            exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
          rw [hCard]
          have hQ : (((List.range 8).filter fun k =>
              percSupport ((u * 17 + (kOff + k) * 5) % 64)).length : ℚ) ≤ 2 :=
            Nat.cast_le.mpr hCnt
          linarith only [hQ]
  have hSPB : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.valW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + k * 5) % 64))| ≤ 39 / 100 := by
    have h := hBoundS sp.valW 0 hValW (percPCnt_le_two (by omega))
    simpa only [Nat.zero_add] using h
  have hSQB : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.gateW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64))| ≤ 39 / 100 :=
    hBoundS sp.gateW 8 hGateW (percQCnt_le_two (by omega))
  unfold Acorn.Cslu.forwardPool0UnitCosted
  dsimp only; rw [costedBind_val, CostedWith.op_val]
  have hObsD :
      max 1 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.obsDim = 64 := rfl
  have hHalfF :
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg.fanIn / 2 = 8 := rfl
  simp only [hObsD, hHalfF]
  rw [foldNatCosted_val]; unfold foldNat
  have hInit1F : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.valB u))).Finite := by
    rw [admitCsluOp_default, admit32_of_finite _ hValB.1]; exact Conversion.widen_finite _ hValB.1
  have hInit2F : (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.gateB u))).Finite := by
    rw [admitCsluOp_default, admit32_of_finite _ hGateB.1]; exact Conversion.widen_finite _ hGateB.1
  have hInit1V : numerical64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.valB u))) = numerical32 (getB32 sp.valB u) := by
    rw [admitCsluOp_default, admit32_of_finite _ hValB.1, numerical_widen_exact _ hValB.1]
  have hInit2V : numerical64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (getB32 sp.gateB u))) = numerical32 (getB32 sp.gateB u) := by
    rw [admitCsluOp_default, admit32_of_finite _ hGateB.1, numerical_widen_exact _ hGateB.1]
  let stepFn : Binary64 × Binary64 → Nat → Binary64 × Binary64 := fun a k =>
    (CostedWith.op R2A2CapSite.sparseForward
      (if getB32 obs ((u * 17 + k * 5) % 64) == .zero then a.1
       else a.1.add ((Conversion.widen (getB32 sp.valW (u * 8 + k))).mul
         (Conversion.widen (getB32 obs ((u * 17 + k * 5) % 64)))),
       if getB32 obs ((u * 17 + (8 + k) * 5) % 64) == .zero then a.2
       else a.2.add ((Conversion.widen (getB32 sp.gateW (u * 8 + k))).mul
         (Conversion.widen (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))))).val
  let out := foldNatRec 8 0
    (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.valB u)),
     Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u)))
    stepFn
  have hOut := pool0_fold_loop sp obs u hu hValW hGateW hValB hGateB hObs stepFn
    (fun _ _ _ => by dsimp only [stepFn]; rw [CostedWith.op_val]) 8 0
    (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.valB u)),
     Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u)))
    rfl hInit1F hInit2F (by simp [hInit1V]) (by simp [hInit2V])
  change out.1.Finite ∧ out.2.Finite ∧
    |numerical64 out.1 - (numerical32 (getB32 sp.valB u) + ∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.valW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + k * 5) % 64)))| ≤ 8 * (1 / 1000000) ∧
    |numerical64 out.2 - (numerical32 (getB32 sp.gateB u) + ∑ k ∈ Finset.range 8,
      numerical32 (getB32 sp.gateW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))| ≤ 8 * (1 / 1000000) at hOut
  have hPost : ∀ (o : Binary64 × Binary64),
      o.1.Finite → o.2.Finite →
      |numerical64 o.1 - (numerical32 (getB32 sp.valB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.valW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + k * 5) % 64)))| ≤ 8 * (1 / 1000000) →
      |numerical64 o.2 - (numerical32 (getB32 sp.gateB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.gateW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))| ≤ 8 * (1 / 1000000) →
      let p := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow o.1)
      let q := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow o.2)
      p.Finite ∧ q.Finite ∧
      |∑ k ∈ Finset.range 8, numerical32 (getB32 sp.valW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + k * 5) % 64))| ≤ 39 / 100 ∧
      |∑ k ∈ Finset.range 8, numerical32 (getB32 sp.gateW (u * 8 + k)) *
        numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64))| ≤ 39 / 100 ∧
      |numerical32 p - (numerical32 (getB32 sp.valB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.valW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + k * 5) % 64)))| ≤ 2 / 100000 ∧
      |numerical32 q - (numerical32 (getB32 sp.gateB u) + ∑ k ∈ Finset.range 8,
        numerical32 (getB32 sp.gateW (u * 8 + k)) *
          numerical32 (getB32 obs ((u * 17 + (8 + k) * 5) % 64)))| ≤ 2 / 100000 ∧
      True := by
    intro o ho1 ho2 he1 he2; dsimp only
    have hO1B : |numerical64 o.1| ≤ 1 := by
      have h1 := abs_le.mp he1; have h2 := abs_le.mp hValB.2; have h3 := abs_le.mp hSPB
      rw [abs_le]; constructor <;> linarith
    have hO2B : |numerical64 o.2| ≤ 1 := by
      have h1 := abs_le.mp he2; have h2 := abs_le.mp hGateB.2; have h3 := abs_le.mp hSQB
      rw [abs_le]; constructor <;> linarith
    have hO1BR : |(numerical64 o.1 : ℝ)| ≤ 1 := by simpa using cast_abs_le_real hO1B
    have hO2BR : |(numerical64 o.2 : ℝ)| ≤ 1 := by simpa using cast_abs_le_real hO2B
    have hNP := narrow_finite_and_error o.1 ho1 (B := 1) (by norm_num) hO1BR
    have hNQ := narrow_finite_and_error o.2 ho2 (B := 1) (by norm_num) hO2BR
    have hNarP : |numerical32 (Conversion.narrow o.1) - numerical64 o.1| ≤ 1 / 100000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hU := ulp32_le_one_p hO1BR
      exact hNP.2.trans (by norm_num at hU; linarith)
    have hNarQ : |numerical32 (Conversion.narrow o.2) - numerical64 o.2| ≤ 1 / 100000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hU := ulp32_le_one_p hO2BR
      exact hNQ.2.trans (by norm_num at hU; linarith)
    simp only [admitCsluOp_default, admit32_of_finite _ hNP.1, admit32_of_finite _ hNQ.1]
    have h1 := abs_le.mp hNarP; have h2 := abs_le.mp he1
    have h3 := abs_le.mp hNarQ; have h4 := abs_le.mp he2
    exact ⟨hNP.1, hNQ.1, hSPB, hSQB,
      by rw [abs_le]; constructor <;> linarith,
      by rw [abs_le]; constructor <;> linarith, trivial⟩
  exact hPost out hOut.1 hOut.2.1 hOut.2.2.1 hOut.2.2.2

private theorem foldNatRec_congr_p {α : Type} (f g : α → Nat → α) (hfg : ∀ a k, f a k = g a k) :
    ∀ rem start acc, foldNatRec rem start acc f = foldNatRec rem start acc g := by
  intro rem; induction rem with
  | zero => intro _ _; rfl
  | succ rem ih => intro start acc; unfold foldNatRec; rw [hfg]; exact ih _ _

private theorem forwardPool0Unit_obs_congr (cfg : Acorn.Cslu.Config)
    (sp : Acorn.R2A2Cap.SparseParams) (o1 o2 : Array Binary32) (u : Nat)
    (hO : ∀ j, getB32 o1 j = getB32 o2 j) :
    (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps cfg sp o1 u).val =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps cfg sp o2 u).val := by
  unfold Acorn.Cslu.forwardPool0UnitCosted
  dsimp only; rw [costedBind_val, costedBind_val, CostedWith.op_val, CostedWith.op_val,
    foldNatCosted_val, foldNatCosted_val]; unfold foldNat
  have hFold := foldNatRec_congr_p
    (fun (ps, qs) k =>
      (let idxP := (u * 17 + k * 5) % max 1 cfg.baseCfg.obsDim
      let idxQ := (u * 17 + (cfg.baseCfg.fanIn / 2 + k) * 5) % max 1 cfg.baseCfg.obsDim
      let xp := getB32 o1 idxP; let xq := getB32 o1 idxQ
      let ps' := if xp == .zero then ps
        else ps.add ((Conversion.widen (getB32 sp.valW (u * (cfg.baseCfg.fanIn / 2) + k))).mul
          (Conversion.widen xp))
      let qs' := if xq == .zero then qs
        else qs.add ((Conversion.widen (getB32 sp.gateW (u * (cfg.baseCfg.fanIn / 2) + k))).mul
          (Conversion.widen xq))
      CostedWith.op R2A2CapSite.sparseForward (ps', qs')).val)
    (fun (ps, qs) k =>
      (let idxP := (u * 17 + k * 5) % max 1 cfg.baseCfg.obsDim
      let idxQ := (u * 17 + (cfg.baseCfg.fanIn / 2 + k) * 5) % max 1 cfg.baseCfg.obsDim
      let xp := getB32 o2 idxP; let xq := getB32 o2 idxQ
      let ps' := if xp == .zero then ps
        else ps.add ((Conversion.widen (getB32 sp.valW (u * (cfg.baseCfg.fanIn / 2) + k))).mul
          (Conversion.widen xp))
      let qs' := if xq == .zero then qs
        else qs.add ((Conversion.widen (getB32 sp.gateW (u * (cfg.baseCfg.fanIn / 2) + k))).mul
          (Conversion.widen xq))
      CostedWith.op R2A2CapSite.sparseForward (ps', qs')).val)
    (fun ⟨ps, qs⟩ k => by dsimp only; rw [hO, hO])
    (cfg.baseCfg.fanIn / 2) 0
    (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.valB u)),
     Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 sp.gateB u)))
  exact congrArg (fun x : Binary64 × Binary64 =>
    let p := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow x.1)
    let q := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow x.2)
    (sparseUnit32 (unitKindOf u) p q, p, q)) hFold

theorem forwardPool0Unit_perc_base_eq (seed : UInt64) (cPos : Bool)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (u : Nat) (hu : u < 32) :
    getB32 (if cPos then percFeats0 seed else percFeats1 seed) u =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
        (percInit seed).sparse obs5 u).val.1 := by
  have hI := cslu_init_perc_props seed
  have hBSz : (percInit seed).cfg.baseCfg.bankSize = 64 := by
    rw [hI.cfg, cslu_perc_cfg_base]; exact cfgForWire_bankSize perceivingProbeWireInterface
  have hOEq : ∀ b : Bool,
      (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
        (if b then perceivingPlusObs else perceivingMinusObs)).val =
      (encodeObsCosted defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface)
        (if b then perceivingPlusObs else perceivingMinusObs)).val := fun b => by
    rw [encodeObsCosted_r2a2OpsFor_eq, cslu_perc_cfg_base]
  have hF : getB32 (if cPos then percFeats0 seed else percFeats1 seed) u =
      (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) (percInit seed).sparse
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
          (if cPos then perceivingPlusObs else perceivingMinusObs)).val u).val.1 := by
    cases cPos
    · simp only [Bool.false_eq_true, ↓reduceIte, percFeats1]
      have h := congrArg Prod.fst (forwardBankCslu_get (percInit seed)
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
          perceivingMinusObs).val
        (Array.replicate 16 .zero) hBSz u (by omega))
      dsimp only at h; rw [ite_eq_left hu, hI.cfg] at h; exact h
    · simp only [↓reduceIte, percFeats0]
      have h := congrArg Prod.fst (forwardBankCslu_get (percInit seed)
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
          (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
          perceivingPlusObs).val
        (Array.replicate 16 .zero) hBSz u (by omega))
      dsimp only at h; rw [ite_eq_left hu, hI.cfg] at h; exact h
  rw [hF]
  have hObsEq : ∀ j, getB32 (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface))
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface).baseCfg
      (if cPos then perceivingPlusObs else perceivingMinusObs)).val j = getB32 obs5 j := by
    intro j; rw [hOEq cPos, encodeObs_perc cPos j, hObs5 j]
  exact congrArg Prod.fst (forwardPool0Unit_obs_congr
    (Acorn.Cslu.Config.forWire perceivingProbeWireInterface) (percInit seed).sparse _ obs5 u hObsEq)

end AcornVerif.V2.CsluPerceivingStep5
