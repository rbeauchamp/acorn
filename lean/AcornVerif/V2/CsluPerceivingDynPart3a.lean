module

public import AcornVerif.V2.CsluPerceivingDynPart2

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

theorem computeJPrev_perc_t12 (seed : UInt64) (a0 : Fin 2) (pa : Fin 2) (cPos : Bool)
    (wMem oldWNl gateWMem prevP prevQ : Array Binary32)
    (hWMem : ∀ i, i < 16 → getB32 wMem (pa.val * 16 + i) =
      getB32 (percInit seed).memHead.wMem (pa.val * 16 + i))
    (hWNlP1 : ∀ u, 32 ≤ u → u < 64 →
      getB32 oldWNl (pa.val * 64 + u) = getB32 (percInit seed).head.wNl (pa.val * 64 + u))
    (hGW : ∀ pu i, pu < 32 → i < 16 →
      (getB32 gateWMem (pu * 16 + i)).Finite ∧
      numerical32 (getB32 gateWMem (pu * 16 + i)) = percGW0 seed pu i)
    (hPrevP : ∀ pu, pu < 32 →
      getB32 prevP (32 + pu) =
        if pu = 6 ∨ pu = 19 then (if cPos then cPos32 else cNeg32)
        else if pu = 9 ∨ pu = 22 then cPos32 else .zero)
    (hPrevQ : ∀ pu, pu < 32 → getB32 prevQ (32 + pu) = .zero) :
    let jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
      wMem oldWNl gateWMem prevP prevQ pa.val).val
    ∀ i, i < 16 →
      (getB32 jp i).Finite ∧
      (i % 2 = 0 →
        numerical32 (getB32 jp i) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
      (i % 2 = 1 →
        let sA : ℚ := if pa = a0 then 1 else -1
        |numerical32 (getB32 jp i) -
          sA * (cSign cPos * percOddC seed a0 i + percOddM seed a0 i)| ≤ 2 / 100000) := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hMU : cfg.memUnits = 16 := by rw [← hCfgDef]; rfl
  have hBS : cfg.baseCfg.bankSize = 64 := by rw [← hCfgDef]; rfl
  have hInit := cslu_init_perc_props seed
  have hWM0 := hInit.wMem
  have hWMOdd := hInit.wMemOdd
  have hWNl0 := hInit.wNlP1
  have hGW0 := hInit.gateWMem
  have hTC := percTanhC_bounds
  have hTanhNegC : (Portable.tanh cNeg32).Finite ∧
      |numerical32 (Portable.tanh cNeg32) + percTanhC| ≤ 1 / 50000 := by
    have hNegEq : cNeg32 = cPos32.negate := by decide
    refine ⟨tanh_finite cNeg32 cNeg32_fin, ?_⟩
    rw [hNegEq, tanh_odd cPos32 cPos32_fin]
    unfold percTanhC; simp
  have hTanh0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Portable.tanh .zero) = .zero := by
    rw [tanh_zero]; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hDtq0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.one.sub (Binary32.zero.mul Binary32.zero)) = Binary32.one := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  have hWMemFB : ∀ i, i < 16 → (getB32 wMem (pa.val * 16 + i)).Finite ∧
      |numerical32 (getB32 wMem (pa.val * 16 + i))| ≤ 1 ∧
      (i % 2 = 1 → getB32 wMem (pa.val * 16 + i) = .zero) := fun i hi => by
    rw [hWMem i hi]
    by_cases hEv : i % 2 = 0
    · have h := hWM0 i hi hEv
      rcases pa with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simpa using ⟨h.1, h.2.2.1.trans (by norm_num), fun hO => by omega⟩
      · simpa using ⟨h.2.1, h.2.2.2.1.trans (by norm_num), fun hO => by omega⟩
    · have hO : i % 2 = 1 := by omega
      rw [hWMOdd pa i hi hO]
      exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num, fun _ => rfl⟩
  have hWNlSign : ∀ pu, pu < 32 →
      let sA : ℚ := if pa = a0 then 1 else -1
      (getB32 oldWNl (pa.val * 64 + (32 + pu))).Finite ∧
      |numerical32 (getB32 oldWNl (pa.val * 64 + (32 + pu)))| ≤ 620 / 10000 ∧
      |numerical32 (getB32 oldWNl (pa.val * 64 + (32 + pu))) -
        sA * percWNl0 seed a0 (32 + pu)| ≤ 1 / 100000 := fun pu hpu => by
    dsimp only
    rw [hWNlP1 (32 + pu) (by omega) (by omega)]
    have h := hWNl0 (32 + pu) (by omega) (by omega)
    by_cases hEq : pa = a0
    · subst hEq; rw [ite_eq_left rfl, one_mul]
      rcases pa with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · refine ⟨by simpa using h.1, by simpa using h.2.2.1, by unfold percWNl0; simp⟩
      · refine ⟨by simpa using h.2.1, by simpa using h.2.2.2.1, by unfold percWNl0; simp⟩
    · rw [ite_eq_right hEq]
      rcases pa with ⟨vp, hvp⟩; rcases a0 with ⟨va, hva⟩
      rcases (by omega : vp = 0 ∨ vp = 1) with rfl | rfl <;>
        rcases (by omega : va = 0 ∨ va = 1) with rfl | rfl
      · exact absurd rfl hEq
      · refine ⟨by simpa using h.1, by simpa using h.2.2.1, ?_⟩
        unfold percWNl0; simp only [zero_mul, zero_add, one_mul, neg_one_mul, sub_neg_eq_add]
        exact h.2.2.2.2
      · refine ⟨by simpa using h.2.1, by simpa using h.2.2.2.1, ?_⟩
        unfold percWNl0; simp only [zero_mul, zero_add, one_mul, neg_one_mul, sub_neg_eq_add]
        rw [add_comm]; exact h.2.2.2.2
      · exact absurd rfl hEq
  unfold Acorn.Cslu.computeJPrevCosted
  simp only [costedBind_val, foldNatCosted_val, CostedWith.op_val]
  rw [hMU, hBS]; unfold foldNat
  have hInitLoop : ∀ rem start (acc : Array Binary64), start + rem = 16 → acc.size = start →
      (∀ j, j < start → (hJ : j < acc.size) →
        (acc[j]'hJ).Finite ∧
        numerical64 (acc[j]'hJ) = numerical32 (getB32 wMem (pa.val * 16 + j))) →
      let out := foldNatRec rem start acc fun a i =>
        a.push (Conversion.widen (getB32 wMem (pa.val * 16 + i)))
      out.size = 16 ∧
      ∀ j, j < 16 → (hJ : j < out.size) →
        (out[j]'hJ).Finite ∧
        numerical64 (out[j]'hJ) = numerical32 (getB32 wMem (pa.val * 16 + j)) := by
    intro rem; induction rem with
    | zero =>
      intro start acc hS hSz hP
      have : start = 16 := by omega
      subst this; exact ⟨hSz, hP⟩
    | succ rem ih =>
      intro start acc hS hSz hP
      unfold foldNatRec; dsimp only
      have hW := widen_fin_val _ (hWMemFB start (by omega)).1
      refine ih (start + 1) _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj hJ => ?_)
      by_cases hE : j = start
      · subst hE; simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]; exact hW
      · have hLt : j < acc.size := by omega
        simp only [Array.getElem_push, hLt, ↓reduceDIte]; exact hP j (by omega) hLt
  have hJ0 := hInitLoop 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h _ => absurd h (Nat.not_lt_zero _))
  generalize hJ0Def : (foldNatRec 16 0 (Array.mkEmpty 16) fun acc i =>
    acc.push (Conversion.widen (getB32 wMem (pa.val * 16 + i)))) = jInit at hJ0 ⊢
  let termOdd (pu i : Nat) : ℚ :=
    if pu = 6 ∨ pu = 19 then
      (if pa = a0 then 1 else -1) * cSign cPos * percWNl0 seed a0 (32 + pu) *
        percTanhC * percGW0 seed pu i
    else if pu = 9 ∨ pu = 22 then
      (if pa = a0 then 1 else -1) * percWNl0 seed a0 (32 + pu) *
        percTanhC * percGW0 seed pu i
    else 0
  have hActiveCard : ∀ n, n ≤ 32 →
      ((Finset.range n).filter fun pu => pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card ≤ 4 :=
    fun n _ => by
    have hSub : ((Finset.range n).filter fun pu => pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22) ⊆
        ({6, 19, 9, 22} : Finset Nat) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨_, h | h | h | h⟩ <;> simp [h]
    have hCard4 : ({6, 19, 9, 22} : Finset Nat).card ≤ 4 := by
      calc ({6, 19, 9, 22} : Finset Nat).card
          ≤ ({19, 9, 22} : Finset Nat).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({9, 22} : Finset Nat).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({22} : Finset Nat).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    exact (Finset.card_le_card hSub).trans hCard4
  have hTermB : ∀ pu i, pu < 32 → i < 16 → |termOdd pu i| ≤ 2 / 100 := fun pu i hpu hi => by
    unfold termOdd
    have hG := (hGW0 pu i hpu hi).2.2
    have hWNl := hWNl0 (32 + pu) (by omega) (by omega)
    have hWB : |percWNl0 seed a0 (32 + pu)| ≤ 620 / 10000 := by
      unfold percWNl0; rcases a0 with ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simpa using hWNl.2.2.1
      · simpa using hWNl.2.2.2.1
    have hGWB : |percGW0 seed pu i| ≤ 3537 / 10000 := hG
    have hSA : |(if pa = a0 then (1 : ℚ) else -1)| = 1 := by split <;> norm_num
    have hCS : |cSign cPos| = 1 := cSign_abs cPos
    have hWT : |percWNl0 seed a0 (32 + pu)| * percTanhC ≤ 4 / 100 :=
      (mul_le_mul hWB hTC.2.2 (by linarith only [hTC.2.1]) (by norm_num)).trans (by norm_num)
    split
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, hSA, hCS, one_mul, one_mul,
        abs_of_nonneg (a := percTanhC) (by linarith only [hTC.2.1])]
      exact (mul_le_mul hWT hGWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · split
      · rw [abs_mul, abs_mul, abs_mul, hSA, one_mul,
          abs_of_nonneg (a := percTanhC) (by linarith only [hTC.2.1])]
        exact (mul_le_mul hWT hGWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
      · rw [abs_zero]; norm_num
  have hInner := computeJPrev_perc_inner seed gateWMem hGW
  let outerStep := fun (jArr : Array Binary64) (pu : Nat) =>
    let u := 32 + pu
    let wOut := getB32 oldWNl (pa.val * 64 + u)
    (CostedWith.ite ((wOut == .zero) = true)
      (fun _ => CostedWith.op R2A2CapSite.scalarOp jArr)
      (fun _ =>
        let tp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevP u))
        let tq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevQ u))
        let dtq := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Binary32.one.sub (tq.mul tq))
        let dQdq := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((wOut.mul tp).mul dtq))
        foldNatCosted 16 jArr fun arr i =>
          let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
          let gw := Conversion.widen (getB32 gateWMem (pu * 16 + i))
          let nxt := cur.add (dQdq.mul gw)
          let arr' := if hI : i < arr.size then arr.set i nxt hI else arr
          CostedWith.op R2A2CapSite.sparseBackprop arr')).val
  have hOuter : ∀ rem start (jArr : Array Binary64), start + rem = 32 → jArr.size = 16 →
      (∀ i, i < 16 → (hI : i < jArr.size) →
        (jArr[i]'hI).Finite ∧
        (i % 2 = 0 → numerical64 (jArr[i]'hI) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
        (i % 2 = 1 →
          |numerical64 (jArr[i]'hI) - ∑ pu ∈ Finset.range start, termOdd pu i| ≤
            ((Finset.range start).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card * (4 / 1000000))) →
      let out := foldNatRec rem start jArr outerStep
      out.size = 16 ∧
      ∀ i, i < 16 → (hI : i < out.size) →
        (out[i]'hI).Finite ∧
        (i % 2 = 0 → numerical64 (out[i]'hI) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
        (i % 2 = 1 →
          |numerical64 (out[i]'hI) - ∑ pu ∈ Finset.range 32, termOdd pu i| ≤ 16 / 1000000) := by
    intro rem; induction rem with
    | zero =>
      intro start jArr hS hSz hP
      unfold foldNatRec; dsimp only
      have : start = 32 := by omega
      subst this
      refine ⟨hSz, fun i hi hI => ⟨(hP i hi hI).1, (hP i hi hI).2.1, fun hO => ?_⟩⟩
      have hC := hActiveCard 32 le_rfl
      have hC' : (((Finset.range 32).filter fun pu =>
          pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card : ℚ) ≤ 4 := by exact_mod_cast hC
      have hPo := (hP i hi hI).2.2 hO
      linarith only [hPo, hC']
    | succ rem ih =>
      intro start jArr hS hSz hP
      unfold foldNatRec
      have hStLt : start < 32 := by omega
      have hJArrB : ∀ i, i < 16 → (hI : i < jArr.size) →
          (jArr[i]'hI).Finite ∧ |numerical64 (jArr[i]'hI)| ≤ 2 := fun i hi hI => by
        refine ⟨(hP i hi hI).1, ?_⟩
        by_cases hEv : i % 2 = 0
        · rw [(hP i hi hI).2.1 hEv]; exact (hWMemFB i hi).2.1.trans (by norm_num)
        · have hO : i % 2 = 1 := by omega
          have hSumB : |∑ pu ∈ Finset.range start, termOdd pu i| ≤ 1 := by
            have hT := Finset.abs_sum_le_sum_abs (fun pu => termOdd pu i) (Finset.range start)
            have hE : ∑ pu ∈ Finset.range start, |termOdd pu i| ≤
                ∑ _pu ∈ Finset.range start, (2 / 100 : ℚ) :=
              Finset.sum_le_sum fun pu hpu =>
                hTermB pu i (by have := Finset.mem_range.mp hpu; omega) hi
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hE
            have hStQ : (start : ℚ) ≤ 32 := by exact_mod_cast (by omega : start ≤ 32)
            linarith only [hT, hE, hStQ]
          have hC : (((Finset.range start).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card : ℚ) ≤ 4 := by
            exact_mod_cast hActiveCard start (by omega)
          have h1 := abs_le.mp ((hP i hi hI).2.2 hO); have h2 := abs_le.mp hSumB
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hC]
      have hSumStep : ∀ i, ∑ pu ∈ Finset.range (start + 1), termOdd pu i =
          (∑ pu ∈ Finset.range start, termOdd pu i) + termOdd start i := fun i =>
        Finset.sum_range_succ _ start
      by_cases hW0 : (getB32 oldWNl (pa.val * 64 + (32 + start)) == .zero) = true
      · have hStep0 : outerStep jArr start = jArr := by
          dsimp only [outerStep]; rw [CostedWith.ite_val, ite_eq_left hW0, CostedWith.op_val]
        rw [hStep0]
        have hW0Eq : getB32 oldWNl (pa.val * 64 + (32 + start)) = .zero := beq_iff_eq.mp hW0
        have hWNlZ := hWNlSign start hStLt
        dsimp only at hWNlZ
        rw [hW0Eq, b32_zero_num, zero_sub, abs_neg] at hWNlZ
        have hW0Small : |percWNl0 seed a0 (32 + start)| ≤ 1 / 100000 := by
          have hS : |(if pa = a0 then (1 : ℚ) else -1)| = 1 := by split <;> norm_num
          rw [abs_mul, hS, one_mul] at hWNlZ; exact hWNlZ.2.2
        refine ih (start + 1) jArr (by omega) hSz (fun i hi hI =>
          ⟨(hP i hi hI).1, (hP i hi hI).2.1, fun hO => ?_⟩)
        rw [hSumStep]
        have hGW0i := (hGW0 start i hStLt hi).2.2
        by_cases hAct : start = 6 ∨ start = 19 ∨ start = 9 ∨ start = 22
        · have hCard : ((Finset.range (start + 1)).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card =
              ((Finset.range start).filter fun pu =>
                pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hAct,
              Finset.card_insert_of_notMem (by simp)]
          have hT0 : |termOdd start i| ≤ 4 / 1000000 := by
            unfold termOdd
            have hS : |(if pa = a0 then (1 : ℚ) else -1)| = 1 := by split <;> norm_num
            have hC : |cSign cPos| = 1 := cSign_abs cPos
            have hGWB : |percGW0 seed start i| ≤ 3537 / 10000 := hGW0i
            have hWT : |percWNl0 seed a0 (32 + start)| * percTanhC ≤ 7 / 1000000 :=
              (mul_le_mul hW0Small hTC.2.2 (by linarith only [hTC.2.1]) (by norm_num)).trans
                (by norm_num)
            split
            · rw [abs_mul, abs_mul, abs_mul, abs_mul, hS, hC, one_mul, one_mul,
                abs_of_nonneg (a := percTanhC) (by linarith only [hTC.2.1])]
              exact (mul_le_mul hWT hGWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
            · split
              · rw [abs_mul, abs_mul, abs_mul, hS, one_mul,
                  abs_of_nonneg (a := percTanhC) (by linarith only [hTC.2.1])]
                exact (mul_le_mul hWT hGWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
              · rw [abs_zero]; norm_num
          rw [hCard]; push_cast
          have h1 := abs_le.mp ((hP i hi hI).2.2 hO); have h2 := abs_le.mp hT0
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        · have hT0 : termOdd start i = 0 := by
            unfold termOdd; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hCard : ((Finset.range (start + 1)).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card =
              ((Finset.range start).filter fun pu =>
                pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card := by
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hAct]
          rw [hT0, add_zero, hCard]; exact (hP i hi hI).2.2 hO
      · have hWNlS := hWNlSign start hStLt
        set wOut := getB32 oldWNl (pa.val * 64 + (32 + start))
        set tp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Portable.tanh (getB32 prevP (32 + start)))
        set dQdq := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((wOut.mul tp).mul Binary32.one))
        have hStep1 : outerStep jArr start = (foldNatCosted 16 jArr fun arr i =>
            let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
            let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
            let nxt := cur.add (dQdq.mul gw)
            CostedWith.op R2A2CapSite.sparseBackprop
              (if hI : i < arr.size then arr.set i nxt hI else arr)).val := by
          dsimp only [outerStep]
          rw [CostedWith.ite_val, ite_eq_right hW0, hPrevQ start hStLt, hTanh0, hDtq0]
        by_cases hAct : start = 6 ∨ start = 19 ∨ start = 9 ∨ start = 22
        · have hTpProps : tp.Finite ∧ |numerical32 tp| ≤ 65 / 100 ∧
              |numerical32 tp - (if start = 6 ∨ start = 19 then cSign cPos * percTanhC
                else percTanhC)| ≤ 1 / 50000 := by
            dsimp only [tp]; rw [hPrevP start hStLt]
            by_cases hCue : start = 6 ∨ start = 19
            · rw [ite_eq_left hCue, ite_eq_left hCue]
              cases cPos
              · simp only [Bool.false_eq_true, ↓reduceIte, cSign, neg_one_mul]
                rw [admitCsluOp_default, admit32_of_finite _ hTanhNegC.1]
                refine ⟨hTanhNegC.1, ?_, ?_⟩
                · have h1 := abs_le.mp hTanhNegC.2
                  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hTC.2.1, hTC.2.2]
                · simpa [sub_neg_eq_add] using hTanhNegC.2
              · simp only [↓reduceIte, cSign, one_mul]
                rw [admitCsluOp_default, admit32_of_finite _ hTC.1]
                exact ⟨hTC.1, by
                    have h1 : (641 / 1000 : ℚ) ≤ numerical32 (Portable.tanh cPos32) := hTC.2.1
                    have h2 : numerical32 (Portable.tanh cPos32) ≤ 643 / 1000 := hTC.2.2
                    rw [abs_le]; constructor <;> linarith only [h1, h2],
                  by unfold percTanhC; simp⟩
            · have hMask : start = 9 ∨ start = 22 := by omega
              rw [ite_eq_right hCue, ite_eq_right hCue, ite_eq_left hMask,
                admitCsluOp_default, admit32_of_finite _ hTC.1]
              exact ⟨hTC.1, by
                  have h1 : (641 / 1000 : ℚ) ≤ numerical32 (Portable.tanh cPos32) := hTC.2.1
                  have h2 : numerical32 (Portable.tanh cPos32) ≤ 643 / 1000 := hTC.2.2
                  rw [abs_le]; constructor <;> linarith only [h1, h2],
                by unfold percTanhC; simp⟩
          have hProdWT : |numerical32 wOut * numerical32 tp| ≤ 42 / 1000 := by
            rw [abs_mul]
            exact (mul_le_mul hWNlS.2.1 hTpProps.2.1 (abs_nonneg _) (by norm_num)).trans
              (by norm_num)
          have hM1 := b32_mul_rel wOut tp hWNlS.1 hTpProps.1 (hProdWT.trans (by norm_num))
          have hM2 := b32_mul_rel (wOut.mul tp) Binary32.one hM1.1 b32_one_fin (by
            rw [abs_mul, b32_one_num, abs_one, mul_one]
            have h1 := abs_le.mp hM1.2
            have hP' := abs_le.mp hProdWT
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2])
          have hDQW : dQdq.Finite ∧
              numerical64 dQdq = numerical32 ((wOut.mul tp).mul Binary32.one) := by
            dsimp only [dQdq]; rw [admitCsluOp_default, admit32_of_finite _ hM2.1]
            exact widen_fin_val _ hM2.1
          have hDQB : |numerical64 dQdq| ≤ 1 / 10 := by
            rw [hDQW.2]
            have h1 := abs_le.mp hM1.2; have h2 := abs_le.mp hM2.2; rw [b32_one_num, mul_one] at h2
            have hP' := abs_le.mp hProdWT
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hP'.1, hP'.2]
          have hIn := hInner start hStLt jArr dQdq hSz hDQW.1 hDQB hJArrB
          rw [hStep1]
          have hCard : ((Finset.range (start + 1)).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card =
              ((Finset.range start).filter fun pu =>
                pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hAct,
              Finset.card_insert_of_notMem (by simp)]
          refine ih (start + 1) _ (by omega) hIn.1 (fun i hi hI => ?_)
          have hI0 : i < jArr.size := by omega
          have hIni := hIn.2 i hi hI hI0
          refine ⟨hIni.1, fun hEv => (hIni.2.1 hEv).trans ((hP i hi hI0).2.1 hEv), fun hO => ?_⟩
          rw [hSumStep, hCard]; push_cast
          have hGW0i := (hGW0 start i hStLt hi).2.2
          have hDQErr : |numerical64 dQdq - (if pa = a0 then (1 : ℚ) else -1) *
              percWNl0 seed a0 (32 + start) *
              (if start = 6 ∨ start = 19 then cSign cPos * percTanhC else percTanhC)| ≤
              1 / 100000 := by
            rw [hDQW.2]
            have h1 := abs_le.mp hM1.2; have h2 := abs_le.mp hM2.2; rw [b32_one_num, mul_one] at h2
            have hWN := hWNlS.2.2; have hTP := hTpProps.2.2
            set wT := (if pa = a0 then (1 : ℚ) else -1) * percWNl0 seed a0 (32 + start)
            set tT := if start = 6 ∨ start = 19 then cSign cPos * percTanhC else percTanhC
            have hTBound : |tT| ≤ 65 / 100 := by
              dsimp only [tT]; split
              · rw [abs_mul, cSign_abs, one_mul, abs_of_nonneg (by linarith only [hTC.2.1])]
                linarith only [hTC.2.2]
              · rw [abs_of_nonneg (by linarith only [hTC.2.1])]; linarith only [hTC.2.2]
            have hDiff : numerical32 wOut * numerical32 tp - wT * tT =
                (numerical32 wOut - wT) * numerical32 tp + wT * (numerical32 tp - tT) := by ring
            have hWTB : |wT| ≤ 620 / 10000 := by
              dsimp only [wT]
              have hS : |(if pa = a0 then (1 : ℚ) else -1)| = 1 := by split <;> norm_num
              rw [abs_mul, hS, one_mul]
              unfold percWNl0; have h0 := hWNl0 (32 + start) (by omega) (by omega)
              rcases a0 with ⟨v, hv⟩
              rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
              · simpa using h0.2.2.1
              · simpa using h0.2.2.2.1
            have hProdE : |numerical32 wOut * numerical32 tp - wT * tT| ≤ 9 / 1000000 := by
              rw [hDiff]
              have hTri := abs_add_le ((numerical32 wOut - wT) * numerical32 tp)
                (wT * (numerical32 tp - tT))
              rw [abs_mul, abs_mul] at hTri
              have hP1 : |numerical32 wOut - wT| * |numerical32 tp| ≤
                  (1 / 100000) * (65 / 100) :=
                mul_le_mul hWN hTpProps.2.1 (abs_nonneg _) (by norm_num)
              have hP2 : |wT| * |numerical32 tp - tT| ≤ (620 / 10000) * (1 / 50000) :=
                mul_le_mul hWTB hTP (abs_nonneg _) (by norm_num)
              linarith only [hTri, hP1, hP2]
            have hPE := abs_le.mp hProdE
            rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hPE.1, hPE.2]
          have hTermEq : (if pa = a0 then (1 : ℚ) else -1) * percWNl0 seed a0 (32 + start) *
              (if start = 6 ∨ start = 19 then cSign cPos * percTanhC else percTanhC) *
              percGW0 seed start i = termOdd start i := by
            unfold termOdd
            by_cases hCue : start = 6 ∨ start = 19
            · rw [ite_eq_left hCue, ite_eq_left hCue]; ring
            · have hMask : start = 9 ∨ start = 22 := by omega
              rw [ite_eq_right hCue, ite_eq_right hCue, ite_eq_left hMask]
          have hTermErr : |numerical64 dQdq * percGW0 seed start i - termOdd start i| ≤
              39 / 10000000 := by
            have hGWB : |percGW0 seed start i| ≤ 3537 / 10000 := hGW0i
            rw [← hTermEq, ← sub_mul, abs_mul]
            exact (mul_le_mul hDQErr hGWB (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have hE1 := abs_le.mp hIni.2.2; have hE2 := abs_le.mp ((hP i hi hI0).2.2 hO)
          have hE3 := abs_le.mp hTermErr
          rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2]
        · have hPrev0 : getB32 prevP (32 + start) = .zero := by
            rw [hPrevP start hStLt, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hTp0 : tp = .zero := by dsimp only [tp]; rw [hPrev0, hTanh0]
          have hDQZ : IsZero64 dQdq := by
            dsimp only [dQdq]; rw [hTp0]
            have hZ1 := b32_mul_signedZero_eq wOut .zero hWNlS.1 (Or.inl rfl)
            have hZ2 := b32_signedZero_mul _ Binary32.one hZ1 b32_one_fin
            have hAdZ : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                ((wOut.mul Binary32.zero).mul Binary32.one)) := by
              rcases hZ2 with h | h <;> rw [h, admitCsluOp_default]
              · rw [admit32_of_finite _ b32_zero_fin]; exact isZero32_zero
              · have hNF : (⟨0x80000000⟩ : Binary32).Finite := by decide
                rw [admit32_of_finite _ hNF]
                exact ⟨hNF, by decide⟩
            exact widen_of_isZero32 hAdZ
          have hIn := hInner start hStLt jArr dQdq hSz hDQZ.1
            (by rw [hDQZ.2, abs_zero]; norm_num) hJArrB
          rw [hStep1]
          have hCard : ((Finset.range (start + 1)).filter fun pu =>
              pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card =
              ((Finset.range start).filter fun pu =>
                pu = 6 ∨ pu = 19 ∨ pu = 9 ∨ pu = 22).card := by
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hAct]
          have hT0 : ∀ i, termOdd start i = 0 := fun i => by
            unfold termOdd; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hInExact : ∀ i, i < 16 → (hI : i < (foldNatCosted 16 jArr fun arr i =>
              let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
              let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
              let nxt := cur.add (dQdq.mul gw)
              CostedWith.op R2A2CapSite.sparseBackprop
                (if hI : i < arr.size then arr.set i nxt hI else arr)).val.size) →
              (hI0 : i < jArr.size) →
              numerical64 ((foldNatCosted 16 jArr fun arr i =>
                let cur := if hI : i < arr.size then arr[i]'hI else PortableTrig.zero64
                let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
                let nxt := cur.add (dQdq.mul gw)
                CostedWith.op R2A2CapSite.sparseBackprop
                  (if hI : i < arr.size then arr.set i nxt hI else arr)).val[i]'hI) =
              numerical64 (jArr[i]'hI0) := by
            rw [foldNatCosted_val]; unfold foldNat; simp only [CostedWith.op_val]
            have hRecZ : ∀ rem st (arr : Array Binary64), st + rem = 16 → arr.size = 16 →
                (∀ j, j < 16 → (hJ : j < arr.size) → (hJ0 : j < jArr.size) →
                  (arr[j]'hJ).Finite ∧ numerical64 (arr[j]'hJ) = numerical64 (jArr[j]'hJ0)) →
                let out := foldNatRec rem st arr fun a i =>
                  let cur := if hI : i < a.size then a[i]'hI else PortableTrig.zero64
                  let gw := Conversion.widen (getB32 gateWMem (start * 16 + i))
                  let nxt := cur.add (dQdq.mul gw)
                  if hI : i < a.size then a.set i nxt hI else a
                out.size = 16 ∧ ∀ j, j < 16 → (hJ : j < out.size) → (hJ0 : j < jArr.size) →
                  numerical64 (out[j]'hJ) = numerical64 (jArr[j]'hJ0) := by
              intro rem; induction rem with
              | zero => intro _ _ _ hSzA hA; exact ⟨hSzA, fun j hj hJ hJ0 => (hA j hj hJ hJ0).2⟩
              | succ rem ihZ =>
                intro st arr hSZ hSzA hA
                unfold foldNatRec; dsimp only
                have hLt : st < arr.size := by omega
                rw [dite_eq_left hLt, dite_eq_left hLt]
                have hWG := (widen_fin_val _ (hGW start st hStLt (by omega)).1).1
                have hMZ := mul64_zero_left hDQZ hWG
                have hAZ := add64_zero_right (hA st (by omega) hLt (by omega)).1 hMZ (by
                  rw [(hA st (by omega) hLt (by omega)).2]
                  exact (hJArrB st (by omega) (by omega)).2.trans (by norm_num))
                refine ihZ (st + 1) _ (by omega) (by rw [Array.size_set, hSzA])
                  (fun k hk hK hK0 => ?_)
                by_cases hE : k = st
                · subst hE; rw [Array.getElem_set_self]
                  exact ⟨hAZ.1, hAZ.2.trans (hA k hk hLt hK0).2⟩
                · rw [Array.getElem_set_ne hLt (by omega) (Ne.symm hE)]; exact hA k hk _ hK0
            exact (hRecZ 16 0 jArr rfl hSz (fun j hj hJ hJ0 =>
              ⟨(hP j hj hJ0).1, by congr 1⟩)).2
          refine ih (start + 1) _ (by omega) hIn.1 (fun i hi hI => ?_)
          have hI0 : i < jArr.size := by omega
          refine ⟨(hIn.2 i hi hI hI0).1,
            fun hEv => ((hIn.2 i hi hI hI0).2.1 hEv).trans ((hP i hi hI0).2.1 hEv),
            fun hO => ?_⟩
          rw [hSumStep, hT0 i, add_zero, hCard, hInExact i hi hI hI0]
          exact (hP i hi hI0).2.2 hO
  have hO := hOuter 32 0 jInit rfl hJ0.1 (fun i hi hI => by
    have h0 := hJ0.2 i hi hI
    refine ⟨h0.1, fun _ => h0.2, fun hO => ?_⟩
    rw [h0.2, (hWMemFB i hi).2.2 hO, b32_zero_num]; simp)
  have hSumEq : ∀ i, ∑ pu ∈ Finset.range 32, termOdd pu i =
      (if pa = a0 then (1 : ℚ) else -1) *
        (cSign cPos * percOddC seed a0 i + percOddM seed a0 i) := fun i => by
    have hSplit : ∀ n, ∑ pu ∈ Finset.range n, termOdd pu i =
        (if 6 < n then termOdd 6 i else 0) + (if 19 < n then termOdd 19 i else 0) +
        (if 9 < n then termOdd 9 i else 0) + (if 22 < n then termOdd 22 i else 0) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases h6 : n = 6
        · subst h6; simp
        · by_cases h19 : n = 19
          · subst h19; simp; ring
          · by_cases h9 : n = 9
            · subst h9; simp
            · by_cases h22 : n = 22
              · subst h22; simp
              · have hT0 : termOdd n i = 0 := by
                  unfold termOdd; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                have hA : (6 < n + 1) ↔ (6 < n) := by omega
                have hB : (19 < n + 1) ↔ (19 < n) := by omega
                have hC : (9 < n + 1) ↔ (9 < n) := by omega
                have hD : (22 < n + 1) ↔ (22 < n) := by omega
                simp [hT0, hA, hB, hC, hD]
    rw [hSplit 32]
    by_cases hEq : pa = a0 <;> simp [hEq, termOdd, percOddC, percOddM] <;> ring
  exact computeJPrev_perc_narrow seed a0 pa cPos wMem
    (foldNatRec 32 0 jInit outerStep) hWMemFB hO.1
    (fun i hi hI =>
      ⟨(hO.2 i hi hI).1, (hO.2 i hi hI).2.1, fun hO1 => by
        rw [← hSumEq i]; exact (hO.2 i hi hI).2.2 hO1⟩)
    (fun i hi => by
      rw [← hSumEq i]
      have hT := Finset.abs_sum_le_sum_abs (fun pu => termOdd pu i) (Finset.range 32)
      have hE : ∑ pu ∈ Finset.range 32, |termOdd pu i| ≤
          ∑ _pu ∈ Finset.range 32, (2 / 100 : ℚ) :=
        Finset.sum_le_sum fun pu hpu => hTermB pu i (Finset.mem_range.mp hpu) hi
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hE
      linarith only [hT, hE])


end AcornVerif.V2.CsluPerceiving
