module

public import AcornVerif.Intent.CsluConsequences
public import AcornVerif.Intent.CsluBlindReading
import Mathlib.Tactic.Linarith

@[expose] public section

namespace AcornVerif.Intent.Cslu.Compare

open LeanIntent AcornVerif.Intent.Cslu

def DecodePrefixFree (m : Model) : Prop :=
  ∀ bs extra word,
    m.decodeState bs = some word → extra ≠ [] → m.decodeState (bs ++ extra) = none

def PreStep3Cslu (w : Model) : Prop :=
  sparseCsluCoreAndRtrl.holds w ∧
  zeroCFloorMaxEmaAndBounds.holds w ∧
  pluggableProposerSeam.holds w ∧
  binary32PrecisionAndTieContract.holds w ∧
  (w.cfg.replayPolicy = .onceOnlyNoReplay ∧
    ∀ tr, w.consumesOnceOnly tr = true ↔ ∀ e ∈ tr, e.datumLag = 0 ∧ e.isReset = false) ∧
  (0 < w.cfg.workCoeffTok ∧ 0 < w.cfg.workCoeffScal ∧ 0 < w.cfg.workCoeffAct ∧
    0 < w.cfg.workCoeffObs ∧ 0 < w.cfg.workCoeffParam ∧ 0 < w.cfg.workConst ∧
    (∀ q, q.maxTokens + q.maxScalars + q.actCount + 1 ≤ w.stepWorkBound q) ∧
    (∀ q₁ q₂, q₁.maxTokens = q₂.maxTokens → q₁.maxScalars = q₂.maxScalars →
      q₁.actCount = q₂.actCount → w.stepWorkBound q₁ = w.stepWorkBound q₂) ∧
    (∀ q, w.stepWorkBound q ≤
      w.cfg.workCoeffTok * q.maxTokens + w.cfg.workCoeffScal * q.maxScalars +
      w.cfg.workCoeffAct * q.actCount + w.cfg.workCoeffObs * w.cfg.obsDim +
      w.cfg.workCoeffParam * w.cfg.paramCount + w.cfg.workConst)) ∧
  (4 ≤ w.cfg.maxStateBytes ∧ w.cfg.schemaTag ≠ 0 ∧
    (∀ word, isFiniteBits32 word = true →
      (w.encodeState word).length ≤ w.cfg.maxStateBytes ∧
        w.decodeState (w.encodeState word) = some word) ∧
    (∀ word extra, isFiniteBits32 word = true → extra ≠ [] →
      w.decodeState (w.encodeState word ++ extra) = none) ∧
    w.decodeState [] = none ∧
    (∀ bs, w.cfg.maxStateBytes < bs.length → w.decodeState bs = none) ∧
    (∀ bs word, w.decodeState bs = some word →
      isFiniteBits32 word = true ∧ bs.length ≤ w.cfg.maxStateBytes))

theorem noDuplicates_iff_nodup (l : List Nat) : Blind.noDuplicates l ↔ l.Nodup := by
  induction l with
  | nil => simp [Blind.noDuplicates]
  | cons x xs ih => simp [Blind.noDuplicates, List.nodup_cons, ih]

theorem blindMaxRat_eq_maxRat (a b : Rat) : Blind.maxRat a b = maxRat a b := rfl

theorem blindClampRat_spec {lo hi : Rat} (hle : lo ≤ hi) (x : Rat) :
    (x < lo → Blind.clampRat lo hi x = lo) ∧
    (hi < x → Blind.clampRat lo hi x = hi) ∧
    (lo ≤ x → x ≤ hi → Blind.clampRat lo hi x = x) := by
  unfold Blind.clampRat
  refine ⟨fun h => ite_eq_left (le_of_lt h),
    fun h => by rw [ite_eq_right (by linarith), ite_eq_left (le_of_lt h)],
    fun h1 h2 => ?_⟩
  by_cases hlo : x ≤ lo
  · rw [ite_eq_left hlo]; linarith
  · rw [ite_eq_right hlo]
    by_cases hhi : hi ≤ x
    · rw [ite_eq_left hhi]; linarith
    · rw [ite_eq_right hhi]

theorem eq_blindClampRat_of_branches {lo hi x y : Rat} (hle : lo ≤ hi)
    (hlo : x < lo → y = lo) (hhi : hi < x → y = hi)
    (hmid : lo ≤ x → x ≤ hi → y = x) :
    y = Blind.clampRat lo hi x := by
  unfold Blind.clampRat
  by_cases h1 : x ≤ lo
  · rw [ite_eq_left h1]
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · exact hlo hlt
    · exact hmid le_rfl hle
  · rw [ite_eq_right h1]
    by_cases h2 : hi ≤ x
    · rw [ite_eq_left h2]
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · exact hhi hlt
      · exact hmid hle le_rfl
    · rw [ite_eq_right h2]
      exact hmid (by linarith) (by linarith)

theorem eq_mul_blindClampRat_of_branches {a q y : Rat}
    (hlo : q < -1 → y = -a) (hhi : 1 < q → y = a)
    (hmid : -1 ≤ q → q ≤ 1 → y = a * q) :
    y = a * Blind.clampRat (-1) 1 q := by
  unfold Blind.clampRat
  by_cases h1 : q ≤ -1
  · rw [ite_eq_left h1]
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · rw [hlo hlt]; linarith
    · exact hmid le_rfl (by norm_num)
  · rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ q
    · rw [ite_eq_left h2]
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · rw [hhi hlt]; linarith
      · exact hmid (by norm_num) le_rfl
    · rw [ite_eq_right h2]
      exact hmid (by linarith) (by linarith)

theorem cslu_implies_blind (m : Model) (hm : cslu.Meets m) : csluBlind.Meets m := by
  obtain ⟨⟨hArch, hAct, hStep, hRtrl⟩, ⟨hB2, hScale, hNorm, hClamp, hCap⟩,
    ⟨hP, hDeb, hNvf, hEwB, hEw0, hEwM, hRew⟩, ⟨hAcc, hFin, hNonFin, hTw, hTie⟩,
    ⟨⟨hRep, hOnce⟩, hWork, hCod⟩⟩ := cslu_meets.mp hm
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, csluBlind, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and,
    Blind.isEven, noDuplicates_iff_nodup, Blind.inClosedInterval, Blind.inOpenInterval,
    Blind.strictlyIncreasingOn, Blind.strictlyIncreasingNonneg, Blind.slotRewireCondition,
    Blind.isFiniteWord32, Blind.isOnlineEvent, Blind.workLowerBound, Blind.workUpperBound,
    blindMaxRat_eq_maxRat]
  refine ⟨⟨hArch.1, hArch.2.2.1, hArch.2.1, hArch.2.2.2.1, hArch.2.2.2.2.1, hArch.2.2.2.2.2.1,
      hArch.2.2.2.2.2.2.1, hArch.2.2.2.2.2.2.2.1⟩,
    ⟨hArch.2.2.2.2.2.2.2.2.1, hArch.2.2.2.2.2.2.2.2.2⟩,
    ⟨hAct.1, hAct.2.1, hAct.2.2.1⟩,
    ⟨hAct.2.2.2.1, fun x ⟨hx1, hx2⟩ => hAct.2.2.2.2.1 x hx1 hx2,
      fun x y ⟨hx1, _⟩ ⟨_, hy2⟩ hlt => hAct.2.2.2.2.2.1 x y hx1 hlt hy2⟩,
    ⟨hAct.2.2.2.2.2.2.1, hAct.2.2.2.2.2.2.2.1,
      fun x y ⟨hx1, _⟩ ⟨_, hy2⟩ hlt => hAct.2.2.2.2.2.2.2.2 x y hx1 hlt hy2⟩,
    fun hPrev g v ⟨hh1, hh2⟩ ⟨hg1, hg2⟩ ⟨hv1, hv2⟩ => hStep hPrev g v hh1 hh2 hg1 hg2 hv1 hv2,
    fun ePrev g dLoc ⟨hg1, hg2⟩ => hRtrl ePrev g dLoc hg1 hg2,
    ⟨hB2.1, hB2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2,
      ⟨hB2.2.1, hB2.2.2.1⟩, hB2.2.2.2.1, hB2.2.2.2.2.1⟩,
    hScale.1, hScale.2.1, ⟨hScale.2.2.1, hScale.2.2.2⟩,
    ⟨hNorm.1, fun gp vNew hv =>
      eq_mul_blindClampRat_of_branches (hNorm.2 gp vNew hv).1 (hNorm.2 gp vNew hv).2.1
        (hNorm.2 gp vNew hv).2.2⟩,
    fun k x =>
      eq_blindClampRat_of_branches
        (by
          cases k
          · simp only [Config.paramLo, Config.paramHi]; linarith [hAct.1, hAct.2.1]
          · simp only [Config.paramLo, Config.paramHi]; linarith [hAct.2.2.1]
          · simp only [Config.paramLo, Config.paramHi]; linarith [hB2.2.2.2.2.2.2.2.2])
        (hClamp k x).1 (hClamp k x).2.1 (hClamp k x).2.2,
    fun val lim hlim => by
      by_cases hle : val ≤ lim
      · rw [ite_eq_left hle]; exact (hCap val lim hlim).1 hle
      · rw [ite_eq_right hle]; exact (hCap val lim hlim).2 (lt_of_not_ge hle),
    ⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2.1⟩, ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩,
      hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
      ⟨hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1⟩, hP.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun ema mass fb => by
      by_cases hpos : 0 < mass
      · rw [ite_eq_left hpos]; exact (hDeb ema mass fb).1 hpos
      · rw [ite_eq_right hpos]; exact (hDeb ema mass fb).2 (not_lt.mp hpos),
    hNvf, ⟨hEwB, hEw0, fun x2 hx2 e₁ e₂ he₁ hlt => hEwM e₁ e₂ x2 he₁ hlt hx2⟩,
    hRew, hAcc,
    fun w => ⟨hFin w, fun hnf => hNonFin w (Bool.eq_false_iff.mpr hnf)⟩,
    ⟨hTw, hTie⟩, ⟨hRep, hOnce⟩,
    ⟨hWork.1, hWork.2.1, hWork.2.2.1, hWork.2.2.2.1, hWork.2.2.2.2.1, hWork.2.2.2.2.2.1⟩,
    ⟨hWork.2.2.2.2.2.2.1, fun q step' => hWork.2.2.2.2.2.2.2.1 { q with lifetimeStep := step' }
      q rfl rfl rfl, hWork.2.2.2.2.2.2.2.2⟩,
    ⟨hCod.1, hCod.2.1⟩, hCod.2.2.1, ⟨hCod.2.2.2.2.1, hCod.2.2.2.2.2.1, hCod.2.2.2.1⟩,
    hCod.2.2.2.2.2.2⟩

theorem blind_implies_cslu (m : Model) (hb : csluBlind.Meets m) : cslu.Meets m := by
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, csluBlind, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and,
    Blind.isEven, noDuplicates_iff_nodup, Blind.inClosedInterval, Blind.inOpenInterval,
    Blind.strictlyIncreasingOn, Blind.strictlyIncreasingNonneg, Blind.slotRewireCondition,
    Blind.isFiniteWord32, Blind.isOnlineEvent, Blind.workLowerBound, Blind.workUpperBound,
    blindMaxRat_eq_maxRat] at hb
  obtain ⟨⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩,
    ⟨h4a, h4b, h4c⟩, ⟨h5a, h5b, h5c⟩, h6, h7,
    ⟨h8a, h8b, h8c, h8d, h8e, ⟨h8f1, h8f2⟩, h8g, h8h⟩, h9, h10, ⟨h11a, h11b⟩,
    ⟨h12a, h12b⟩, h13, h14,
    ⟨⟨h15a1, h15a2⟩, ⟨h15b1, h15b2⟩, ⟨h15c1, h15c2⟩, h15d, h15e, h15f, ⟨h15g1, h15g2⟩, h15h⟩,
    h16, h17, ⟨h18a, h18b, h18c⟩, h19, h20, h21, ⟨h22a, h22b⟩, ⟨h23a, h23b⟩,
    ⟨h24a, h24b, h24c, h24d, h24e, h24f⟩, ⟨h25a, h25b, h25c⟩, ⟨h26a, h26b⟩, h27,
    ⟨h28a, h28b, h28c⟩, h29⟩ := hb
  refine cslu_meets.mpr ⟨⟨⟨h1a, h1c, h1b, h1d, h1e, h1f, h1g, h1h, h2a, h2b⟩,
      ⟨h3a, h3b, h3c, h4a, fun z h1 h2 => h4b z ⟨h1, h2⟩,
        fun z₁ z₂ h1 hlt h2 => h4c z₁ z₂ ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ hlt,
        h5a, h5b, fun z₁ z₂ h1 hlt h2 => h5c z₁ z₂ ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ hlt⟩,
      ⟨fun hPrev g v hh1 hh2 hg1 hg2 hv1 hv2 => h6 hPrev g v ⟨hh1, hh2⟩ ⟨hg1, hg2⟩ ⟨hv1, hv2⟩,
        fun ePrev g dLoc hg1 hg2 => h7 ePrev g dLoc ⟨hg1, hg2⟩⟩⟩,
    ⟨⟨h8a, h8f1, h8f2, h8g, h8h, h8b, h8c, h8d, h8e⟩, ⟨h9, h10, h11a, h11b⟩,
      ⟨h12a, fun gp vNew hv => by
        have hs := blindClampRat_spec (lo := (-1 : Rat)) (hi := 1) (by norm_num)
          (gp / (vNew + m.cfg.epsSlot))
        refine ⟨fun h => by rw [h12b gp vNew hv, hs.1 h, mul_neg_one],
          fun h => by rw [h12b gp vNew hv, hs.2.1 h, mul_one],
          fun h1 h2 => by rw [h12b gp vNew hv, hs.2.2 h1 h2]⟩⟩,
      ⟨fun k x => by
        have hle : m.cfg.paramLo k ≤ m.cfg.paramHi k := by
          cases k
          · simp only [Config.paramLo, Config.paramHi]; linarith
          · simp only [Config.paramLo, Config.paramHi]; linarith
          · simp only [Config.paramLo, Config.paramHi]; linarith
        have hs := blindClampRat_spec hle x
        rw [h13 k x]
        exact hs,
      fun val lim hlim =>
        ⟨fun h => by rw [h14 val lim hlim, ite_eq_left h],
          fun h => by rw [h14 val lim hlim, ite_eq_right (not_le.mpr h)]⟩⟩⟩,
    ⟨⟨h15a1, h15a2, h15b1, h15b2, h15c1, h15c2, h15d, h15e, h15f, h15g1, h15g2, h15h⟩,
      ⟨fun ema mass fb =>
        ⟨fun h => by rw [h16 ema mass fb, ite_eq_left h],
          fun h => by rw [h16 ema mass fb, ite_eq_right (not_lt.mpr h)]⟩,
        h17, h18a, h18b, fun e₁ e₂ x2 he₁ hlt hx2 => h18c x2 hx2 e₁ e₂ he₁ hlt, h19⟩⟩,
    ⟨h20, fun b hb => (h21 b).1 hb, fun b hb => (h21 b).2 (by simp [hb]), h22a, h22b⟩,
    ⟨⟨h23a, h23b⟩,
      ⟨h24a, h24b, h24c, h24d, h24e, h24f, h25a,
        fun q₁ q₂ hm1 hm2 hm3 => by
          have hq : q₂ = { q₁ with lifetimeStep := q₂.lifetimeStep } := by
            cases q₁; cases q₂; simp_all
          rw [hq]; exact (h25b q₁ q₂.lifetimeStep).symm, h25c⟩,
      ⟨h26a, h26b, h27, h28c, h28a, h28b, h29⟩⟩⟩

theorem cslu_iff_blind (m : Model) : cslu.Meets m ↔ csluBlind.Meets m :=
  ⟨cslu_implies_blind m, blind_implies_cslu m⟩

theorem preStep3_and_prefixFree_iff_cslu (m : Model) :
    cslu.Meets m ↔ PreStep3Cslu m ∧ DecodePrefixFree m := by
  constructor
  · intro hm
    obtain ⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, hRt, hPf, hNil, hOv, hSnd⟩ := cslu_meets.mp hm
    exact ⟨⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, hRt,
      fun word extra hw he => hPf (m.encodeState word) extra word (hRt word hw).2 he,
      hNil, hOv, hSnd⟩, hPf⟩
  · rintro ⟨⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, hRt, _, hNil, hOv, hSnd⟩, hPf⟩
    exact cslu_meets.mpr ⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, hRt, hPf, hNil, hOv, hSnd⟩

theorem nonPrefixFreeCodecModel_passes_preStep3 : PreStep3Cslu nonPrefixFreeCodecModel := by
  obtain ⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, _, _, _, _, _⟩ := cslu_meets.mp baseModel_meets
  refine ⟨h1, h2, h3, h4, hOnce, hW, hC1, hC2, ?_, ?_, by decide, ?_, ?_⟩
  · intro word hw
    refine ⟨(by simp only [nonPrefixFreeCodecModel, baseModel, encodeU32, baseConfig,
      List.length_cons, List.length_nil]; decide), ?_⟩
    simp only [nonPrefixFreeCodecModel, baseModel]
    have hne1 : encodeU32 word ≠ [0x01] := by
      intro h; have := congrArg List.length h; simp [encodeU32] at this
    have hne2 : encodeU32 word ≠ [0x01, 0x02] := by
      intro h; have := congrArg List.length h; simp [encodeU32] at this
    rw [ite_eq_right hne1, ite_eq_right hne2]
    exact decodeU32_encodeU32 hw
  · intro word extra _ he
    simp only [nonPrefixFreeCodecModel, baseModel]
    have hlen : 4 < (encodeU32 word ++ extra).length := by
      cases extra with
      | nil => exact absurd rfl he
      | cons _ _ => simp [encodeU32]
    have hne1 : encodeU32 word ++ extra ≠ [0x01] := fun h => by rw [h] at hlen; simp at hlen
    have hne2 : encodeU32 word ++ extra ≠ [0x01, 0x02] := fun h => by
      rw [h] at hlen; simp at hlen
    rw [ite_eq_right hne1, ite_eq_right hne2]
    exact decodeU32_oversized hlen
  · intro bs hbs
    simp only [nonPrefixFreeCodecModel, baseModel, baseConfig] at hbs ⊢
    have hne1 : bs ≠ [0x01] := fun h => by subst h; simp at hbs
    have hne2 : bs ≠ [0x01, 0x02] := fun h => by subst h; simp at hbs
    rw [ite_eq_right hne1, ite_eq_right hne2]
    exact decodeU32_oversized (by omega)
  · intro bs word h
    simp only [nonPrefixFreeCodecModel, baseModel, baseConfig] at h ⊢
    by_cases h1 : bs = [0x01]
    · rw [ite_eq_left h1] at h; cases h; subst h1; exact ⟨by decide, by decide⟩
    · rw [ite_eq_right h1] at h
      by_cases h2 : bs = [0x01, 0x02]
      · rw [ite_eq_left h2] at h; cases h; subst h2; exact ⟨by decide, by decide⟩
      · rw [ite_eq_right h2] at h
        have ⟨hf, hl⟩ := decodeU32_some h
        exact ⟨hf, by omega⟩

theorem nonPrefixFreeCodecModel_separates_preStep3 :
    PreStep3Cslu nonPrefixFreeCodecModel ∧
      ¬ cslu.Meets nonPrefixFreeCodecModel ∧ ¬ csluBlind.Meets nonPrefixFreeCodecModel := by
  have hnot : ¬ cslu.Meets nonPrefixFreeCodecModel := fun hm =>
    (rulesOutFailureModes_holds nonPrefixFreeCodecModel hm).2.2.2.2.2.2.2.2.2.2 rfl
  exact ⟨nonPrefixFreeCodecModel_passes_preStep3, hnot,
    fun hb => hnot (blind_implies_cslu nonPrefixFreeCodecModel hb)⟩

theorem baseModel_meets_both : cslu.Meets baseModel ∧ csluBlind.Meets baseModel :=
  ⟨baseModel_meets, cslu_implies_blind baseModel baseModel_meets⟩

theorem fastDecayModel_meets_both : cslu.Meets fastDecayModel ∧ csluBlind.Meets fastDecayModel :=
  ⟨fastDecayModel_meets, cslu_implies_blind fastDecayModel fastDecayModel_meets⟩

theorem failureModes_fail_both :
    (¬ cslu.Meets cFloorLeakModel ∧ ¬ csluBlind.Meets cFloorLeakModel) ∧
    (¬ cslu.Meets noDebiasModel ∧ ¬ csluBlind.Meets noDebiasModel) ∧
    (¬ cslu.Meets noNullFloorModel ∧ ¬ csluBlind.Meets noNullFloorModel) ∧
    (¬ cslu.Meets noRtrlModel ∧ ¬ csluBlind.Meets noRtrlModel) ∧
    (¬ cslu.Meets noGateModel ∧ ¬ csluBlind.Meets noGateModel) ∧
    (¬ cslu.Meets unboundedBiasModel ∧ ¬ csluBlind.Meets unboundedBiasModel) ∧
    (¬ cslu.Meets nanPassModel ∧ ¬ csluBlind.Meets nanPassModel) ∧
    (¬ cslu.Meets replayModel ∧ ¬ csluBlind.Meets replayModel) ∧
    (¬ cslu.Meets growingWorkModel ∧ ¬ csluBlind.Meets growingWorkModel) ∧
    (¬ cslu.Meets trailingCodecModel ∧ ¬ csluBlind.Meets trailingCodecModel) ∧
    (¬ cslu.Meets nonPrefixFreeCodecModel ∧ ¬ csluBlind.Meets nonPrefixFreeCodecModel) := by
  have hfail {m : Model} (h : ¬ cslu.Meets m) : ¬ cslu.Meets m ∧ ¬ csluBlind.Meets m :=
    ⟨h, fun hb => h (blind_implies_cslu m hb)⟩
  exact ⟨hfail fun hm => (rulesOutFailureModes_holds _ hm).1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.2.2.2.2.1 rfl,
    hfail fun hm => (rulesOutFailureModes_holds _ hm).2.2.2.2.2.2.2.2.2.2 rfl⟩

end AcornVerif.Intent.Cslu.Compare
