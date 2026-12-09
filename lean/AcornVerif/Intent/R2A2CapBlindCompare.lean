module

public import AcornVerif.Intent.R2A2CapConsequences
public import AcornVerif.Intent.R2A2CapBlindReading
import Mathlib.Tactic.Linarith

@[expose] public section

namespace AcornVerif.Intent.R2A2Cap.Compare

open LeanIntent AcornVerif.Intent.R2A2Cap

def FiniteWordsPreserved (m : Model) : Prop :=
  ∀ b, isFiniteBits32 b = true → m.admitWord32 b = b

def UpdateBetaClampsBoundary (m : Model) : Prop :=
  ∀ b β dβ,
    (β + dβ < m.cfg.betaMin → m.updateBeta (b, β, dβ) = m.cfg.betaMin) ∧
    (m.cfg.betaMaxOf b < β + dβ → m.updateBeta (b, β, dβ) = m.cfg.betaMaxOf b)

def BiasTransferClampsBoundary (m : Model) : Prop :=
  ∀ wb fm wu,
    (wb + fm * wu < -m.cfg.weightBound → m.biasTransfer (wb, fm, wu) = -m.cfg.weightBound) ∧
    (m.cfg.weightBound < wb + fm * wu → m.biasTransfer (wb, fm, wu) = m.cfg.weightBound)

theorem natToRat_eq_cast (n : Nat) : natToRat n = (n : Rat) := by
  simp [natToRat]

theorem r2a2Cap_biasTransfer_bounds {w : Model} (hw : r2a2Cap.Meets w) (wb fm wu : Rat) :
    -w.cfg.weightBound ≤ w.biasTransfer (wb, fm, wu) ∧
      w.biasTransfer (wb, fm, wu) ≤ w.cfg.weightBound := by
  have hb := (r2a2Cap_meets.mp hw).2.2.2.1.2
  have hpos := hb.1; have hc := hb.2 wb fm wu
  by_cases h1 : wb + fm * wu < -w.cfg.weightBound
  · rw [hc.1 h1]; exact ⟨le_rfl, by linarith⟩
  · by_cases h2 : w.cfg.weightBound < wb + fm * wu
    · rw [hc.2.1 h2]; exact ⟨by linarith, le_rfl⟩
    · rw [hc.2.2 (by linarith) (by linarith)]; exact ⟨by linarith, by linarith⟩

theorem r2a2Cap_admit_finite {w : Model} (hw : r2a2Cap.Meets w) (b : UInt32) :
    isFiniteBits32 (w.admitWord32 b) = true := by
  have h5 := (r2a2Cap_meets.mp hw).2.2.2.2
  cases hf : isFiniteBits32 b
  · rw [h5.2.1 b hf]; decide
  · rw [h5.1 b hf]; exact hf

theorem r2a2Cap_implies_blind (m : Model) (hm : r2a2Cap.Meets m) : r2a2CapBlind.Meets m := by
  obtain ⟨⟨hArch, hAct⟩, ⟨hBud, hBeta⟩, hUtil, ⟨hGt, hBias⟩, hBin⟩ := r2a2Cap_meets.mp hm
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2CapBlind, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and,
    isEven, noDuplicateIndices, allIndicesBelow, inClosedInterval, strictlyIncreasingFrom,
    gtEligibleCriteria, isFiniteWord32, withinTieWindow, natToRat_eq_cast]
  refine ⟨hArch.1, hArch.2.1, hArch.2.2.2.2.1, ⟨hArch.2.2.1, hArch.2.2.2.1⟩, hArch.2.2.2.2.2.1,
    hArch.2.2.2.2.2.2.1, hArch.2.2.2.2.2.2.2.1, fun idxs hi => (hArch.2.2.2.2.2.2.2.2 idxs hi).1,
    fun idxs hi => (hArch.2.2.2.2.2.2.2.2 idxs hi).2.1,
    fun idxs hi => (hArch.2.2.2.2.2.2.2.2 idxs hi).2.2,
    hAct.1, hAct.2.1, hAct.2.2.1, hAct.2.2.2.1, hAct.2.2.2.2,
    ⟨hBud.1, hBud.2.1, hBud.2.2.1⟩, hBud.2.2.2.1, ⟨hBud.2.2.2.2.1, hBud.2.2.2.2.2.1⟩,
    ⟨hBud.2.2.2.2.2.2.1, hBud.2.2.2.2.2.2.2.2.1, hBud.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hBud.2.2.2.2.2.2.2.1, hBud.2.2.2.2.2.2.2.2.2.1, hBud.2.2.2.2.2.2.2.2.2.2.2⟩,
    hBeta.1, hBeta.2.1, hBeta.2.2.1, hBeta.2.2.2.1, r2a2Cap_updateBeta_bounds hm,
    fun b β dβ ⟨hlo, hhi⟩ => (hBeta.2.2.2.2 b β dβ).2.2 hlo hhi,
    hUtil.1, hUtil.2.1, hUtil.2.2.1, fun ws hws σ₁ σ₂ h1 h12 => hUtil.2.2.2 σ₁ σ₂ ws h1 h12 hws,
    hGt.1, hGt.2.1, hGt.2.2, hBias.1, r2a2Cap_biasTransfer_bounds hm,
    fun wb fm wu ⟨hlo, hhi⟩ => (hBias.2 wb fm wu).2.2 hlo hhi,
    r2a2Cap_admit_finite hm,
    fun w hw => hBin.2.1 w (Bool.eq_false_iff.mpr hw),
    ⟨0x3f800000, by rw [hBin.1 0x3f800000 (by decide)]; decide⟩,
    hBin.2.2.1, hBin.2.2.2⟩

theorem blind_and_step3_catches_implies_r2a2Cap {m : Model}
    (hb : r2a2CapBlind.Meets m) (hf : FiniteWordsPreserved m)
    (hub : UpdateBetaClampsBoundary m) (hbt : BiasTransferClampsBoundary m) :
    r2a2Cap.Meets m := by
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2CapBlind, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and,
    isEven, noDuplicateIndices, allIndicesBelow, inClosedInterval, strictlyIncreasingFrom,
    gtEligibleCriteria, isFiniteWord32, withinTieWindow, natToRat_eq_cast] at hb
  obtain ⟨h1, h2, h3, ⟨h4a, h4b⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    ⟨h16a, h16b, h16c⟩, h17, ⟨h18a, h18b⟩, ⟨h19a, h19b, h19c⟩, ⟨h20a, h20b, h20c⟩,
    h21, h22, h23, h24, _, h26, h27, h28, h29, h30, h31, h32, h33, h34, _, h36,
    _, h38, _, h40, h41⟩ := hb
  refine r2a2Cap_meets.mpr ⟨⟨⟨h1, h2, h4a, h4b, h3, h5, h6, h7,
      fun idxs hi => ⟨h8 idxs hi, h9 idxs hi, h10 idxs hi⟩⟩,
    ⟨h11, h12, h13, h14, h15⟩⟩,
    ⟨⟨h16a, h16b, h16c, h17, h18a, h18b, h19a, h20a, h19b, h20b, h19c, h20c⟩,
    ⟨h21, h22, h23, h24, fun b β dβ =>
      ⟨(hub b β dβ).1, (hub b β dβ).2, fun hlo hhi => h26 b β dβ ⟨hlo, hhi⟩⟩⟩⟩,
    ⟨h27, h28, h29, fun σ₁ σ₂ ws hlo hlt hws => h30 ws hws σ₁ σ₂ hlo hlt⟩,
    ⟨⟨h31, h32, h33⟩, ⟨h34, fun wb fm wu =>
      ⟨(hbt wb fm wu).1, (hbt wb fm wu).2, fun hlo hhi => h36 wb fm wu ⟨hlo, hhi⟩⟩⟩⟩,
    ⟨hf, fun b hbf => h38 b (by simp [hbf]), h40, h41⟩⟩

theorem meets_iff_blind_and_step3_catches (m : Model) :
    r2a2Cap.Meets m ↔
      r2a2CapBlind.Meets m ∧
        FiniteWordsPreserved m ∧ UpdateBetaClampsBoundary m ∧ BiasTransferClampsBoundary m :=
  ⟨fun hm => ⟨r2a2Cap_implies_blind m hm, (r2a2Cap_meets.mp hm).2.2.2.2.1,
      fun b β dβ => let h := (r2a2Cap_meets.mp hm).2.1.2.2.2.2.2 b β dβ; ⟨h.1, h.2.1⟩,
      fun wb fm wu => let h := (r2a2Cap_meets.mp hm).2.2.2.1.2.2 wb fm wu; ⟨h.1, h.2.1⟩⟩,
    fun ⟨hb, hf, hub, hbt⟩ => blind_and_step3_catches_implies_r2a2Cap hb hf hub hbt⟩

def constFiniteAdmitModel : Model :=
  { baseModel with admitWord32 := fun b => if isFiniteBits32 b then 0x3f800000 else 0 }

def wraparoundBetaModel : Model :=
  { baseModel with updateBeta := fun (b, β, dβ) =>
      if baseConfig.betaMin ≤ β + dβ ∧ β + dβ ≤ baseConfig.betaMaxOf b
      then β + dβ else baseConfig.betaMin }

def wraparoundBiasModel : Model :=
  { baseModel with biasTransfer := fun (wb, fm, wu) =>
      if -baseConfig.weightBound ≤ wb + fm * wu ∧ wb + fm * wu ≤ baseConfig.weightBound
      then wb + fm * wu else -baseConfig.weightBound }

theorem constFiniteAdmitModel_separates :
    r2a2CapBlind.Meets constFiniteAdmitModel ∧ ¬ r2a2Cap.Meets constFiniteAdmitModel := by
  have hb := r2a2Cap_implies_blind baseModel baseModel_meets
  refine ⟨?_, fun hm => ?_⟩
  · simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2CapBlind,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true, true_and, isFiniteWord32] at hb ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, _, _, _,
      h40, h41⟩ := hb
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
      fun w => by simp only [constFiniteAdmitModel]; split <;> decide,
      fun w hw => by simp [constFiniteAdmitModel, hw],
      ⟨0x3f800000, by decide⟩, h40, h41⟩
  · have h0 := (r2a2Cap_meets.mp hm).2.2.2.2.1 0 (by decide)
    exact absurd h0 (by decide)

theorem wraparoundBetaModel_separates :
    r2a2CapBlind.Meets wraparoundBetaModel ∧ ¬ r2a2Cap.Meets wraparoundBetaModel := by
  have hb := r2a2Cap_implies_blind baseModel baseModel_meets
  refine ⟨?_, fun hm => ?_⟩
  · simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2CapBlind,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true, true_and, inClosedInterval] at hb ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, _, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41⟩ := hb
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, ?_, ?_, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41⟩
    · intro b β dβ; simp only [wraparoundBetaModel]
      split
      · assumption
      · exact ⟨le_rfl, le_of_lt (h21 b)⟩
    · intro b β dβ hin; simp only [wraparoundBetaModel] at hin ⊢
      exact ite_eq_left hin
  · have hhi := ((r2a2Cap_meets.mp hm).2.1.2.2.2.2.2 .linear 0 0).2.1
      (by simp only [wraparoundBetaModel, baseModel, baseConfig, Config.betaMaxOf]; norm_num)
    simp only [wraparoundBetaModel, baseModel, baseConfig, Config.betaMaxOf] at hhi
    norm_num at hhi

theorem wraparoundBiasModel_separates :
    r2a2CapBlind.Meets wraparoundBiasModel ∧ ¬ r2a2Cap.Meets wraparoundBiasModel := by
  have hb := r2a2Cap_implies_blind baseModel baseModel_meets
  refine ⟨?_, fun hm => ?_⟩
  · simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, r2a2CapBlind,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true, true_and, inClosedInterval] at hb ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, _, _, h37, h38,
      h39, h40, h41⟩ := hb
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, ?_, ?_, h37, h38,
      h39, h40, h41⟩
    · intro wb fm wu; simp only [wraparoundBiasModel]
      split
      · assumption
      · exact ⟨le_rfl, by simp only [baseModel, baseConfig]; norm_num⟩
    · intro wb fm wu hin; simp only [wraparoundBiasModel] at hin ⊢
      exact ite_eq_left hin
  · have hhi := ((r2a2Cap_meets.mp hm).2.2.2.1.2.2 600 0 0).2.1
      (by simp only [wraparoundBiasModel, baseModel, baseConfig]; norm_num)
    simp only [wraparoundBiasModel, baseModel, baseConfig] at hhi
    norm_num at hhi

theorem not_blind_implies_r2a2Cap : ¬ (∀ m, r2a2CapBlind.Meets m → r2a2Cap.Meets m) := fun h =>
  constFiniteAdmitModel_separates.2 (h constFiniteAdmitModel constFiniteAdmitModel_separates.1)

theorem baseModel_meets_both : r2a2Cap.Meets baseModel ∧ r2a2CapBlind.Meets baseModel :=
  ⟨baseModel_meets, r2a2Cap_implies_blind baseModel baseModel_meets⟩

theorem failureModes_fail_both :
    (¬ r2a2Cap.Meets uncappedBetaModel ∧ ¬ r2a2CapBlind.Meets uncappedBetaModel) ∧
    (¬ r2a2Cap.Meets meanUtilModel ∧ ¬ r2a2CapBlind.Meets meanUtilModel) ∧
    (¬ r2a2Cap.Meets thresholdGtModel ∧ ¬ r2a2CapBlind.Meets thresholdGtModel) ∧
    (¬ r2a2Cap.Meets nanPassModel ∧ ¬ r2a2CapBlind.Meets nanPassModel) ∧
    (¬ r2a2Cap.Meets frozenBetaModel ∧ ¬ r2a2CapBlind.Meets frozenBetaModel) ∧
    (¬ r2a2Cap.Meets frozenGtModel ∧ ¬ r2a2CapBlind.Meets frozenGtModel) := by
  have hf := fun w hw => rulesOutFailureModes_holds w hw
  refine ⟨⟨fun h => (hf _ h).1 rfl, fun h => ?_⟩,
    ⟨fun h => (hf _ h).2.1 rfl, fun h => ?_⟩,
    ⟨fun h => (hf _ h).2.2.1 rfl, fun h => ?_⟩,
    ⟨fun h => (hf _ h).2.2.2.1 rfl, fun h => ?_⟩,
    ⟨fun h => (hf _ h).2.2.2.2.1 rfl, fun h => ?_⟩,
    ⟨fun h => (hf _ h).2.2.2.2.2 rfl, fun h => ?_⟩⟩
  · have hcap : uncappedBetaModel.stepSize (uncappedBetaModel.cfg.betaMaxOf .linear) ≤
        uncappedBetaModel.cfg.etaOf .linear :=
      h.2 ⟨"stepSize_block_cap",
          fun m => ∀ b : Block, m.stepSize (m.cfg.betaMaxOf b) ≤ m.cfg.etaOf b⟩
        (by simp [r2a2CapBlind]) .linear
    simp only [uncappedBetaModel, baseModel, baseConfig, Config.betaMaxOf, Config.etaOf] at hcap
    norm_num at hcap
  · have h0 : meanUtilModel.perturbationUtil (0, 1) = 0 :=
      h.2 ⟨"perturbationUtil_zero_at_zero_sigma",
          fun m => ∀ ws : Rat, m.perturbationUtil (0, ws) = 0⟩
        (by simp [r2a2CapBlind]) 1
    simp only [meanUtilModel, maxZero] at h0; norm_num at h0
  · have hgt : thresholdGtModel.gtEligible ⟨0, 1, 1, 0, 0, false⟩ = true ↔
        gtEligibleCriteria thresholdGtModel.cfg ⟨0, 1, 1, 0, 0, false⟩ :=
      h.2 ⟨"gtEligible_iff",
          fun m => ∀ q : GtQuery, m.gtEligible q = true ↔ gtEligibleCriteria m.cfg q⟩
        (by simp [r2a2CapBlind]) ⟨0, 1, 1, 0, 0, false⟩
    exact Bool.noConfusion (hgt.mp rfl).1
  · have hfin : isFiniteWord32 (nanPassModel.admitWord32 0x7fc00000) :=
      h.2 ⟨"admitWord32_always_finite",
          fun m => ∀ w : UInt32, isFiniteWord32 (m.admitWord32 w)⟩
        (by simp [r2a2CapBlind]) 0x7fc00000
    simp only [isFiniteWord32, nanPassModel] at hfin; exact absurd hfin (by decide)
  · have hbd : inClosedInterval frozenBetaModel.cfg.betaMin
        (frozenBetaModel.cfg.betaMaxOf .linear) (frozenBetaModel.updateBeta (.linear, 0, 0)) :=
      h.2 ⟨"updateBeta_in_bounds", fun m => ∀ (b : Block) (β dβ : Rat),
          inClosedInterval m.cfg.betaMin (m.cfg.betaMaxOf b) (m.updateBeta (b, β, dβ))⟩
        (by simp [r2a2CapBlind]) .linear 0 0
    have hhi := hbd.2
    simp only [frozenBetaModel, baseModel, baseConfig, Config.betaMaxOf] at hhi; norm_num at hhi
  · have hgt : frozenGtModel.gtEligible ⟨400, 1, 1, 0, 0, true⟩ = true ↔
        gtEligibleCriteria frozenGtModel.cfg ⟨400, 1, 1, 0, 0, true⟩ :=
      h.2 ⟨"gtEligible_iff",
          fun m => ∀ q : GtQuery, m.gtEligible q = true ↔ gtEligibleCriteria m.cfg q⟩
        (by simp [r2a2CapBlind]) ⟨400, 1, 1, 0, 0, true⟩
    exact Bool.noConfusion (hgt.mpr ⟨rfl, Nat.le_refl _,
      by simp only [frozenGtModel, baseModel, baseConfig]; norm_num, le_rfl⟩)

end AcornVerif.Intent.R2A2Cap.Compare
