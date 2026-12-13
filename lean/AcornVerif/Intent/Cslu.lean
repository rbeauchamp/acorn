module
public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.CsluTypes
import Mathlib.Tactic.Linarith
@[expose] public section
namespace AcornVerif.Intent.Cslu
open LeanIntent

def clampRat (lo hi x : Rat) : Rat := if x < lo then lo else if hi < x then hi else x
def maxRat (a b : Rat) : Rat := if a ≤ b then b else a
def maxZero (x : Rat) : Rat := if 0 ≤ x then x else 0
def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x
def withinWindow (q qMax win : Rat) : Prop := -win ≤ qMax - q ∧ qMax - q ≤ win

def sparseCsluCoreAndRtrl : Clause Model :=
  ⟨"sparse 1-gate CSLU has positive dims, even unit count, duplicate-free sparse wiring, \
    bounded monotone activations, exact convex latching h'=(1-g)h+gv, and exact online RTRL trace",
    fun w =>
      (0 < w.cfg.obsDim ∧ 2 ≤ w.cfg.memUnits ∧ w.cfg.memUnits % 2 = 0 ∧
        0 < w.cfg.sparseFanIn ∧ w.cfg.sparseFanIn ≤ w.cfg.obsDim ∧
        0 < w.cfg.adaptSlots ∧ w.cfg.adaptSlots ≤ w.cfg.sparseFanIn ∧ 0 < w.cfg.actCount ∧
        w.cfg.slotIndices.length = w.cfg.memUnits ∧
        (∀ idxs ∈ w.cfg.slotIndices,
          idxs.length = w.cfg.sparseFanIn ∧ idxs.Nodup ∧ ∀ j ∈ idxs, j < w.cfg.obsDim)) ∧
      (w.cfg.bgMin < 0 ∧ 0 < w.cfg.bgMax ∧ 0 < w.cfg.bvBound ∧
        (∀ z, 0 ≤ w.unitAct (.gate, z) ∧ w.unitAct (.gate, z) ≤ 1) ∧
        (∀ z, w.cfg.bgMin ≤ z → z ≤ w.cfg.bgMax →
          0 < w.unitAct (.gate, z) ∧ w.unitAct (.gate, z) < 1) ∧
        (∀ z₁ z₂, w.cfg.bgMin ≤ z₁ → z₁ < z₂ → z₂ ≤ w.cfg.bgMax →
          w.unitAct (.gate, z₁) < w.unitAct (.gate, z₂)) ∧
        (∀ z, -1 ≤ w.unitAct (.value, z) ∧ w.unitAct (.value, z) ≤ 1) ∧
        w.unitAct (.value, 0) = 0 ∧
        (∀ z₁ z₂, -w.cfg.bvBound ≤ z₁ → z₁ < z₂ → z₂ ≤ w.cfg.bvBound →
          w.unitAct (.value, z₁) < w.unitAct (.value, z₂))) ∧
      ((∀ hPrev g v, -1 ≤ hPrev → hPrev ≤ 1 → 0 ≤ g → g ≤ 1 → -1 ≤ v → v ≤ 1 →
          w.csluStep (hPrev, g, v) = (1 - g) * hPrev + g * v) ∧
        (∀ ePrev g dLoc, 0 ≤ g → g ≤ 1 →
          w.rtrlTrace (ePrev, g, dLoc) = (1 - g) * ePrev + dLoc))⟩

def zeroCFloorMaxEmaAndBounds : Clause Model :=
  ⟨"zero-c_floor smooth Max-EMA freezes idle slots at ag=0 while tracking peaks and contracting \
    active slots, Lipschitz slotNormStep stays in [-alphaRec, alphaRec], clampParam clamps \
    3-branch onto param bounds, and capScale caps L2 row norms and recurrent overshoot",
    fun w =>
      (0 < w.cfg.alphaRec ∧ 0 < w.cfg.etaRec ∧ w.cfg.etaRec < 1 ∧ 0 < w.cfg.lv ∧
        2 * w.cfg.lv < 1 ∧ 0 < w.cfg.epsSlot ∧ 0 < w.cfg.gateL2Max ∧ 0 < w.cfg.valL2Max ∧
        0 < w.cfg.weightBound) ∧
      ((∀ vOld ag, 0 ≤ w.slotScaleUpdate (vOld, ag)) ∧
        (∀ vOld, 0 ≤ vOld → w.slotScaleUpdate (vOld, 0) = vOld) ∧
        (∀ vOld ag, 0 ≤ vOld → 0 ≤ ag →
          ag ≤ w.slotScaleUpdate (vOld, ag) ∧ w.slotScaleUpdate (vOld, ag) ≤ maxRat vOld ag) ∧
        (∀ vOld ag, 0 < ag → ag < vOld → w.slotScaleUpdate (vOld, ag) < vOld)) ∧
      ((∀ gp vNew, -w.cfg.alphaRec ≤ w.slotNormStep (gp, vNew) ∧
          w.slotNormStep (gp, vNew) ≤ w.cfg.alphaRec) ∧
        (∀ gp vNew, 0 ≤ vNew →
          (gp / (vNew + w.cfg.epsSlot) < -1 → w.slotNormStep (gp, vNew) = -w.cfg.alphaRec) ∧
          (1 < gp / (vNew + w.cfg.epsSlot) → w.slotNormStep (gp, vNew) = w.cfg.alphaRec) ∧
          (-1 ≤ gp / (vNew + w.cfg.epsSlot) → gp / (vNew + w.cfg.epsSlot) ≤ 1 →
            w.slotNormStep (gp, vNew) = w.cfg.alphaRec * (gp / (vNew + w.cfg.epsSlot))))) ∧
      ((∀ k x,
          (x < w.cfg.paramLo k → w.clampParam (k, x) = w.cfg.paramLo k) ∧
          (w.cfg.paramHi k < x → w.clampParam (k, x) = w.cfg.paramHi k) ∧
          (w.cfg.paramLo k ≤ x → x ≤ w.cfg.paramHi k → w.clampParam (k, x) = x)) ∧
        (∀ val lim, 0 < lim →
          (val ≤ lim → w.capScale (val, lim) = 1) ∧
          (lim < val → w.capScale (val, lim) = lim / val)))⟩

def pluggableProposerSeam : Clause Model :=
  ⟨"pluggable proposer/decay policy lies in (0, 1) with Class-A EMA debiasing, null-variance \
    floor, monotone energy-weighted event clock, and calm slot-rewire eligibility",
    fun w =>
      (0 < w.cfg.proposer.trDecay ∧ w.cfg.proposer.trDecay < 1 ∧
        0 < w.cfg.proposer.varDecay ∧ w.cfg.proposer.varDecay < 1 ∧
        0 < w.cfg.proposer.tdEmaRate ∧ w.cfg.proposer.tdEmaRate < 1 ∧
        0 < w.cfg.proposer.energyEps ∧ 0 < w.cfg.proposer.minSlotAge ∧
        0 < w.cfg.proposer.slotUtilCeiling ∧ 0 < w.cfg.proposer.evictRatio ∧
        w.cfg.proposer.evictRatio < 1 ∧ 0 < w.cfg.proposer.minProposalScore) ∧
      ((∀ ema mass fb,
          (0 < mass → w.debiasEma (ema, mass, fb) = ema / mass) ∧
          (mass ≤ 0 → w.debiasEma (ema, mass, fb) = fb)) ∧
        (∀ s2Emp s2Null, 0 ≤ s2Emp → 0 ≤ s2Null →
          w.nullVarFloor (s2Emp, s2Null) = maxRat s2Emp s2Null) ∧
        (∀ e x2, 0 ≤ e → 0 ≤ x2 → 0 ≤ w.eventWeight (e, x2) ∧ w.eventWeight (e, x2) ≤ 1) ∧
        (∀ x2, 0 ≤ x2 → w.eventWeight (0, x2) = 0) ∧
        (∀ e₁ e₂ x2, 0 ≤ e₁ → e₁ < e₂ → 0 ≤ x2 →
          w.eventWeight (e₁, x2) < w.eventWeight (e₂, x2)) ∧
        (∀ q, w.slotRewireEligible q = true ↔
          (q.proposalReady = true ∧ w.cfg.proposer.minSlotAge ≤ q.slotAge ∧
            q.slotUtil < w.cfg.proposer.slotUtilCeiling ∧
            q.currentChanScore < w.cfg.proposer.evictRatio * q.candChanScore)))⟩

def binary32PrecisionAndTieContract : Clause Model :=
  ⟨"wide Binary64 inner accumulation, finite-preserving Binary32 state admission zeroing NaN/Inf, \
    and exact tie-window readout",
    fun w =>
      w.cfg.accumPrecision = .wide64 ∧
      (∀ b, isFiniteBits32 b = true → w.admitWord32 b = b) ∧
      (∀ b, isFiniteBits32 b = false → w.admitWord32 b = 0) ∧
      0 ≤ w.cfg.tieWindow ∧
      (∀ q qMax, w.selectTie (q, qMax) = true ↔ withinWindow q qMax w.cfg.tieWindow)⟩

def onlineResourceAndCodecContract : Clause Model :=
  ⟨"strict OnceOnlyNoReplay stream consumption, lifetime-independent linear CostedWith step work, \
    and Format.BoundedExact finite-admitting checkpoint round-trip",
    fun w =>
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
        (∀ bs extra word, w.decodeState bs = some word → extra ≠ [] →
          w.decodeState (bs ++ extra) = none) ∧
        w.decodeState [] = none ∧
        (∀ bs, w.cfg.maxStateBytes < bs.length → w.decodeState bs = none) ∧
        (∀ bs word, w.decodeState bs = some word →
          isFiniteBits32 word = true ∧ bs.length ≤ w.cfg.maxStateBytes))⟩

def mUnitAct : Member Model := ⟨"unitAct", ActKind × Rat, Rat, fun w => w.unitAct⟩
def mCsluStep : Member Model := ⟨"csluStep", Rat × Rat × Rat, Rat, fun w => w.csluStep⟩
def mRtrlTrace : Member Model := ⟨"rtrlTrace", Rat × Rat × Rat, Rat, fun w => w.rtrlTrace⟩
def mSlotScale : Member Model := ⟨"slotScaleUpdate", Rat × Rat, Rat, fun w => w.slotScaleUpdate⟩
def mSlotNorm : Member Model := ⟨"slotNormStep", Rat × Rat, Rat, fun w => w.slotNormStep⟩
def mClampParam : Member Model := ⟨"clampParam", ParamKind × Rat, Rat, fun w => w.clampParam⟩
def mCapScale : Member Model := ⟨"capScale", Rat × Rat, Rat, fun w => w.capScale⟩
def mDebiasEma : Member Model := ⟨"debiasEma", Rat × Rat × Rat, Rat, fun w => w.debiasEma⟩
def mNullFloor : Member Model := ⟨"nullVarFloor", Rat × Rat, Rat, fun w => w.nullVarFloor⟩
def mEventWt : Member Model := ⟨"eventWeight", Rat × Rat, Rat, fun w => w.eventWeight⟩
def mSlotRewire : Member Model :=
  ⟨"slotRewireEligible", SlotQuery, Bool, fun w => w.slotRewireEligible⟩
def mAdmit32 : Member Model := ⟨"admitWord32", UInt32, UInt32, fun w => w.admitWord32⟩
def mSelectTie : Member Model := ⟨"selectTie", Rat × Rat, Bool, fun w => w.selectTie⟩
def mOnceOnly : Member Model :=
  ⟨"consumesOnceOnly", List StreamEvent, Bool, fun w => w.consumesOnceOnly⟩
def mStepWork : Member Model := ⟨"stepWorkBound", WorkQuery, Nat, fun w => w.stepWorkBound⟩
def mEncode : Member Model := ⟨"encodeState", UInt32, List UInt8, fun w => w.encodeState⟩
def mDecode : Member Model := ⟨"decodeState", List UInt8, Option UInt32, fun w => w.decodeState⟩

def cslu : IntentRecord Model where
  shape := .bundle (fun w => w.cfg) mUnitAct
    [mCsluStep, mRtrlTrace, mSlotScale, mSlotNorm, mClampParam, mCapScale, mDebiasEma,
      mNullFloor, mEventWt, mSlotRewire, mAdmit32, mSelectTie, mOnceOnly, mStepWork, mEncode,
      mDecode]
  dom := []
  props := [sparseCsluCoreAndRtrl, zeroCFloorMaxEmaAndBounds, pluggableProposerSeam,
    binary32PrecisionAndTieContract, onlineResourceAndCodecContract]
  vocab := [
    ⟨"finite Binary32 word", UInt32, fun b => isFiniteBits32 b = true⟩,
    ⟨"convex latching keeps hidden state in [-1, 1]", Model × Rat × Rat × Rat,
      fun x => -1 ≤ x.1.csluStep (x.2.1, x.2.2.1, x.2.2.2) ∧
        x.1.csluStep (x.2.1, x.2.2.1, x.2.2.2) ≤ 1⟩,
    ⟨"zero-c_floor slot scale freezes idle slot", Model × Rat,
      fun x => x.1.slotScaleUpdate (x.2, 0) = x.2⟩,
    ⟨"bounded exact checkpoint round-trip", Model × UInt32,
      fun x => (x.1.encodeState x.2).length ≤ x.1.cfg.maxStateBytes ∧
        x.1.decodeState (x.1.encodeState x.2) = some x.2⟩]

theorem cslu_meets {w : Model} :
    cslu.Meets w ↔
      sparseCsluCoreAndRtrl.holds w ∧ zeroCFloorMaxEmaAndBounds.holds w ∧
        pluggableProposerSeam.holds w ∧ binary32PrecisionAndTieContract.holds w ∧
        onlineResourceAndCodecContract.holds w := by
  simp only [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, cslu, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, true_and]

def squashUnit (z : Rat) : Rat := z / (1 + absRat z)
def baseSlotScale (lv eps vOld ag : Rat) : Rat :=
  let v := maxZero vOld; let a := maxZero ag
  let lvEff := 2 * lv * a / (a + v + eps)
  maxRat a ((1 - lvEff) * v + lvEff * a)
def encodeU32 (w : UInt32) : List UInt8 :=
  let n := w.toNat
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]
def decodeU32 : List UInt8 → Option UInt32
  | [b0, b1, b2, b3] =>
    let w := UInt32.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
    if isFiniteBits32 w then some w else none
  | _ => none
def baseProposer : ProposerPolicy :=
  { trDecay := 1 / 200, varDecay := 1 / 100, tdEmaRate := 1 / 200, energyEps := 1 / 1000000,
    minSlotAge := 512, slotUtilCeiling := 1 / 20, evictRatio := 1 / 2, minProposalScore := 1 / 4 }
def baseConfig : Config :=
  { obsDim := 4, memUnits := 2, sparseFanIn := 2, adaptSlots := 1, actCount := 2,
    slotIndices := [[0, 1], [2, 3]], bgMin := -6, bgMax := 4, bvBound := 4,
    gateL2Max := 6, valL2Max := 6, weightBound := 512, alphaRec := 1 / 20, etaRec := 1 / 10,
    lv := 1 / 100, epsSlot := 1 / 10000, tieWindow := 1 / 1000000, accumPrecision := .wide64,
    replayPolicy := .onceOnlyNoReplay, workCoeffTok := 2, workCoeffScal := 2, workCoeffAct := 600,
    workCoeffObs := 32, workCoeffParam := 24, workConst := 1024, maxStateBytes := 65536,
    schemaTag := 0x43534c5500000001, proposer := baseProposer }
def baseModel : Model where
  cfg := baseConfig
  unitAct := fun (k, z) => match k with | .gate => (1 + squashUnit z) / 2 | .value => squashUnit z
  csluStep := fun (hPrev, g, v) => (1 - g) * hPrev + g * v
  rtrlTrace := fun (ePrev, g, dLoc) => (1 - g) * ePrev + dLoc
  slotScaleUpdate := fun (vOld, ag) => baseSlotScale baseConfig.lv baseConfig.epsSlot vOld ag
  slotNormStep := fun (gp, vNew) =>
    baseConfig.alphaRec * clampRat (-1) 1 (gp / (maxZero vNew + baseConfig.epsSlot))
  clampParam := fun (k, x) => clampRat (baseConfig.paramLo k) (baseConfig.paramHi k) x
  capScale := fun (val, lim) => if val ≤ lim then 1 else lim / val
  debiasEma := fun (ema, mass, fb) => if 0 < mass then ema / mass else fb
  nullVarFloor := fun (s2Emp, s2Null) => maxRat s2Emp s2Null
  eventWeight := fun (e, x2) =>
    maxZero e / (maxZero e + maxZero x2 + baseConfig.proposer.energyEps)
  slotRewireEligible := fun q =>
    q.proposalReady && decide (baseConfig.proposer.minSlotAge ≤ q.slotAge) &&
      decide (q.slotUtil < baseConfig.proposer.slotUtilCeiling) &&
      decide (q.currentChanScore < baseConfig.proposer.evictRatio * q.candChanScore)
  admitWord32 := fun b => if isFiniteBits32 b then b else 0
  selectTie := fun (q, qMax) =>
    decide (-baseConfig.tieWindow ≤ qMax - q ∧ qMax - q ≤ baseConfig.tieWindow)
  consumesOnceOnly := fun tr => tr.all fun e => decide (e.datumLag = 0) && !e.isReset
  stepWorkBound := fun q => q.maxTokens + q.maxScalars + q.actCount + 1
  encodeState := encodeU32
  decodeState := decodeU32

theorem clampRat_bounds {lo hi : Rat} (hle : lo ≤ hi) (x : Rat) :
    lo ≤ clampRat lo hi x ∧ clampRat lo hi x ≤ hi := by
  unfold clampRat
  split <;> first | exact ⟨le_rfl, hle⟩ | (split <;> first | exact ⟨hle, le_rfl⟩ |
    (constructor <;> linarith))
theorem clampRat_spec {lo hi : Rat} (hle : lo ≤ hi) (x : Rat) :
    (x < lo → clampRat lo hi x = lo) ∧ (hi < x → clampRat lo hi x = hi) ∧
      (lo ≤ x → x ≤ hi → clampRat lo hi x = x) := by
  unfold clampRat
  refine ⟨fun h => ite_eq_left h, fun h => by rw [ite_eq_right (by linarith), ite_eq_left h],
    fun h1 h2 => by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩
theorem squashUnit_strictBounds (z : Rat) : -1 < squashUnit z ∧ squashUnit z < 1 := by
  unfold squashUnit absRat
  split <;> rename_i h
  · have hd : (0 : Rat) < 1 + z := by linarith
    exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : (0 : Rat) < 1 + -z := by linarith
    exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩
theorem squashUnit_strictMono {z₁ z₂ : Rat} (h : z₁ < z₂) : squashUnit z₁ < squashUnit z₂ := by
  unfold squashUnit absRat
  split <;> split <;> rename_i h1 h2
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · linarith
  · have d1 : z₁ / (1 + -z₁) < 0 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have d2 : 0 ≤ z₂ / (1 + z₂) := div_nonneg h2 (by linarith)
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
theorem baseSlotScale_props {lv eps : Rat} (hlv : 0 < lv) (hlv2 : 2 * lv < 1) (heps : 0 < eps) :
    (∀ vOld ag, 0 ≤ baseSlotScale lv eps vOld ag) ∧
    (∀ vOld, 0 ≤ vOld → baseSlotScale lv eps vOld 0 = vOld) ∧
    (∀ vOld ag, 0 ≤ vOld → 0 ≤ ag →
      ag ≤ baseSlotScale lv eps vOld ag ∧ baseSlotScale lv eps vOld ag ≤ maxRat vOld ag) ∧
    (∀ vOld ag, 0 < ag → ag < vOld → baseSlotScale lv eps vOld ag < vOld) := by
  refine ⟨fun vOld ag => ?_, fun vOld hv => ?_, fun vOld ag hv ha => ?_, fun vOld ag ha hlt => ?_⟩
  · unfold baseSlotScale; dsimp only
    have h0 : 0 ≤ maxZero ag := by unfold maxZero; split <;> linarith
    unfold maxRat; split <;> linarith
  · unfold baseSlotScale maxZero maxRat
    simp [hv]
  · unfold baseSlotScale maxZero
    simp only [hv, ha, ↓reduceIte]
    have hd : 0 < ag + vOld + eps := by linarith
    have hnn : 0 ≤ 2 * lv * ag / (ag + vOld + eps) :=
      div_nonneg (by nlinarith) (le_of_lt hd)
    have hle2 : 2 * lv * ag / (ag + vOld + eps) ≤ 2 * lv := by
      rw [div_le_iff₀ hd]; nlinarith
    have hcomb : (1 - 2 * lv * ag / (ag + vOld + eps)) * vOld +
        2 * lv * ag / (ag + vOld + eps) * ag ≤ maxRat vOld ag := by
      unfold maxRat; split <;> nlinarith
    have hmaxA : ag ≤ maxRat vOld ag := by unfold maxRat; split <;> linarith
    constructor
    · unfold maxRat; split <;> linarith
    · unfold maxRat; split
      · exact hcomb
      · exact hmaxA
  · unfold baseSlotScale maxZero
    have hv : 0 ≤ vOld := by linarith
    have ha0 : 0 ≤ ag := le_of_lt ha
    simp only [hv, ha0, ↓reduceIte]
    have hd : 0 < ag + vOld + eps := by linarith
    have hlpos : 0 < 2 * lv * ag / (ag + vOld + eps) := div_pos (by nlinarith) hd
    have hdec : (1 - 2 * lv * ag / (ag + vOld + eps)) * vOld +
        2 * lv * ag / (ag + vOld + eps) * ag < vOld := by nlinarith
    unfold maxRat; split <;> linarith
theorem decodeU32_encodeU32 {w : UInt32} (hf : isFiniteBits32 w = true) :
    decodeU32 (encodeU32 w) = some w := by
  have hw : w.toNat < 4294967296 := w.toBitVec.isLt
  have hbyte (k : Nat) : (UInt8.ofNat (k % 256)).toNat = k % 256 := by
    simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]; omega
  have hnat : (UInt8.ofNat (w.toNat % 256)).toNat +
      256 * ((UInt8.ofNat ((w.toNat / 256) % 256)).toNat +
      256 * ((UInt8.ofNat ((w.toNat / 65536) % 256)).toNat +
        256 * (UInt8.ofNat ((w.toNat / 16777216) % 256)).toNat)) = w.toNat := by
    rw [hbyte, hbyte, hbyte, hbyte]; omega
  unfold decodeU32 encodeU32; dsimp only; rw [hnat, UInt32.ofNat_toNat, hf]; rfl
theorem decodeU32_oversized {bs : List UInt8} (h : 4 < bs.length) : decodeU32 bs = none := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at h
  | _ :: _ :: _ :: _ :: _ :: _ => rfl
theorem decodeU32_some {bs : List UInt8} {w : UInt32} (h : decodeU32 bs = some w) :
    isFiniteBits32 w = true ∧ bs.length = 4 := by
  match bs with
  | [b0, b1, b2, b3] =>
    unfold decodeU32 at h; dsimp only at h
    by_cases hf : isFiniteBits32 (UInt32.ofNat
      (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))) = true
    · rw [ite_eq_left hf] at h; cases h; exact ⟨hf, rfl⟩
    · rw [ite_eq_right hf] at h; cases h
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases h
theorem decodeU32_append {bs extra : List UInt8} {w : UInt32}
    (h : decodeU32 bs = some w) (he : extra ≠ []) :
    decodeU32 (bs ++ extra) = none := by
  have hl := (decodeU32_some h).2
  cases extra with
  | nil => exact absurd rfl he
  | cons _ _ => exact decodeU32_oversized (by rw [List.length_append, hl]; simp)
theorem baseModel_meets : cslu.Meets baseModel := by
  refine cslu_meets.mpr ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun idxs h => by
        simp only [baseModel, baseConfig, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide⟩
  · refine ⟨by simp [baseModel, baseConfig], by simp [baseModel, baseConfig],
      by simp [baseModel, baseConfig],
      fun z => by
        have := squashUnit_strictBounds z; simp only [baseModel]; constructor <;> linarith,
      fun z _ _ => by
        have := squashUnit_strictBounds z; simp only [baseModel]; constructor <;> linarith,
      fun _ _ _ h _ => by simp only [baseModel]; linarith [squashUnit_strictMono h],
      fun z => by
        have := squashUnit_strictBounds z; simp only [baseModel]; constructor <;> linarith,
      by simp [baseModel, squashUnit, absRat],
      fun _ _ _ h _ => squashUnit_strictMono h⟩
  · exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · simp only [baseModel, baseConfig]; norm_num
  · exact baseSlotScale_props
      (by simp only [baseConfig]; norm_num)
      (by simp only [baseConfig]; norm_num)
      (by simp only [baseConfig]; norm_num)
  · refine ⟨fun gp vNew => ?_, fun gp vNew hv => ?_⟩
    · have hb := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num)
        (gp / (maxZero vNew + baseConfig.epsSlot))
      simp only [baseModel, baseConfig] at hb ⊢; constructor <;> nlinarith
    · have hmz : maxZero vNew = vNew := ite_eq_left hv
      have hs := clampRat_spec (lo := (-1 : Rat)) (hi := 1) (by norm_num)
        (gp / (vNew + baseConfig.epsSlot))
      refine ⟨fun h => by simp only [baseModel, hmz, hs.1 h, mul_neg_one],
        fun h => by simp only [baseModel, hmz, hs.2.1 h, mul_one],
        fun h1 h2 => by simp only [baseModel, hmz, hs.2.2 h1 h2]⟩
  · refine ⟨fun k x => clampRat_spec (by
        cases k <;> simp [baseModel, baseConfig, Config.paramLo, Config.paramHi]; norm_num) x,
      fun val lim _ => ⟨fun h => by simp [baseModel, h],
        fun h => by simp [baseModel, not_le.mpr h]⟩⟩
  · simp only [baseModel, baseConfig, baseProposer]; norm_num
  · refine ⟨fun ema mass fb => ⟨fun h => by simp [baseModel, h],
        fun h => by simp [baseModel, not_lt.mpr h]⟩,
      fun _ _ _ _ => rfl,
      fun e x2 he hx => by
        simp only [baseModel, maxZero, he, hx, ↓reduceIte, baseConfig, baseProposer]
        have hd : 0 < e + x2 + 1 / 1000000 := by linarith
        exact ⟨div_nonneg he (le_of_lt hd), (div_le_iff₀ hd).mpr (by linarith)⟩,
      fun x2 hx => by simp [baseModel, maxZero, hx],
      fun e₁ e₂ x2 h1 hlt hx => by
        have h2 : 0 ≤ e₂ := by linarith
        simp only [baseModel, maxZero, h1, h2, hx, ↓reduceIte, baseConfig, baseProposer]
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith,
      fun q => by simp [baseModel, Bool.and_eq_true, decide_eq_true_eq, and_assoc]⟩
  · exact ⟨rfl, fun b hb => by simp [baseModel, hb], fun b hb => by simp [baseModel, hb],
      by simp [baseModel, baseConfig],
      fun q qMax => by simp [baseModel, withinWindow, decide_eq_true_eq]⟩
  · exact ⟨rfl, fun tr => by simp [baseModel, List.all_eq_true, Bool.and_eq_true]⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ => Nat.le_refl _, fun _ _ h1 h2 h3 => by simp [baseModel, h1, h2, h3],
      fun q => by simp only [baseModel, baseConfig, Config.paramCount]; omega⟩
  · refine ⟨by decide, by decide,
      fun w hw => ⟨by simp only [baseModel, encodeU32, baseConfig, List.length_cons,
        List.length_nil]; decide, decodeU32_encodeU32 hw⟩,
      fun _ _ _ h he => decodeU32_append h he, rfl,
      fun _ hbs => decodeU32_oversized (by simp only [baseModel, baseConfig] at hbs; omega),
      fun _ _ h =>
        let ⟨hf, hl⟩ := decodeU32_some h
        ⟨hf, by simp only [baseModel, baseConfig]; omega⟩⟩

theorem cslu_state_bounded {w : Model} (hw : cslu.Meets w) {hPrev g v : Rat}
    (hh : -1 ≤ hPrev ∧ hPrev ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    -1 ≤ w.csluStep (hPrev, g, v) ∧ w.csluStep (hPrev, g, v) ≤ 1 := by
  rw [(cslu_meets.mp hw).1.2.2.1 hPrev g v hh.1 hh.2 hg.1 hg.2 hv.1 hv.2]
  constructor <;> nlinarith
theorem proposerDecay_swap_meets {w : Model} (hw : cslu.Meets w) {tr' var' td' : Rat}
    (htr : 0 < tr' ∧ tr' < 1) (hvar : 0 < var' ∧ var' < 1) (htd : 0 < td' ∧ td' < 1) :
    cslu.Meets { w with cfg := { w.cfg with proposer :=
      { w.cfg.proposer with trDecay := tr', varDecay := var', tdEmaRate := td' } } } := by
  obtain ⟨h1, h2, ⟨hp, hpo⟩, h4, h5⟩ := cslu_meets.mp hw
  exact cslu_meets.mpr ⟨h1, h2, ⟨⟨htr.1, htr.2, hvar.1, hvar.2, htd.1, htd.2,
    hp.2.2.2.2.2.2⟩, hpo⟩, h4, h5⟩
theorem cslu_o1 : ∀ g ∈ o1 cslu, Nonempty g.1 := o1_wellTyped cslu
theorem cslu_o2Run : O2Run cslu :=
  (o2Run_correct _).mpr ⟨baseModel, baseModel_meets.1, baseModel_meets.2⟩
theorem cslu_o2 : O2 cslu := by
  refine (o2_correct _).mpr ⟨⟨baseModel, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [cslu, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨0x3f800000, by decide⟩
  · exact ⟨(baseModel, 0, 0, 0), cslu_state_bounded baseModel_meets ⟨by norm_num, by norm_num⟩
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨(baseModel, 1), (cslu_meets.mp baseModel_meets).2.1.2.1.2.1 1 (by norm_num)⟩
  · exact ⟨(baseModel, 0x3f800000),
      (cslu_meets.mp baseModel_meets).2.2.2.2.2.2.2.2.1 0x3f800000 (by decide)⟩
def cFloorLeakModel : Model :=
  { baseModel with slotScaleUpdate := fun (vOld, ag) =>
      if ag = 0 then (199 / 200) * maxZero vOld
      else baseSlotScale baseConfig.lv baseConfig.epsSlot vOld ag }
def noDebiasModel : Model := { baseModel with debiasEma := fun (ema, _, _) => ema }
def nanPassModel : Model := { baseModel with admitWord32 := id }
def replayModel : Model := { baseModel with consumesOnceOnly := fun _ => true }
theorem cslu_o3 : O3 cslu := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [cslu, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨{ baseModel with cfg := { baseConfig with slotIndices := [[0, 0], [2, 3]] } },
      fun h => absurd (h.1.2.2.2.2.2.2.2.2.2 [0, 0] (by simp)).2.1 (by decide)⟩
  · exact ⟨cFloorLeakModel, fun h => by
      have := h.2.1.2.1 1 (by norm_num)
      simp only [cFloorLeakModel, maxZero] at this; norm_num at this⟩
  · exact ⟨noDebiasModel, fun h => by
      have := (h.2.1 1 (1 / 2) 0).1 (by norm_num)
      simp only [noDebiasModel] at this; norm_num at this⟩
  · exact ⟨nanPassModel, fun h => absurd (h.2.2.1 0x7fc00000 (by decide)) (by decide)⟩
  · exact ⟨replayModel, fun h => by
      have h1 := ((h.1.2 [⟨1, false⟩]).mp rfl) ⟨1, false⟩ (by simp)
      exact absurd h1.1 (by decide)⟩
theorem cslu_o4 : O4 cslu := by
  refine (o4_correct _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨c, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17⟩
      ⟨c', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ hc hm
    cases hc
    cases hm mUnitAct (by simp); cases hm mCsluStep (by simp); cases hm mRtrlTrace (by simp)
    cases hm mSlotScale (by simp); cases hm mSlotNorm (by simp); cases hm mClampParam (by simp)
    cases hm mCapScale (by simp); cases hm mDebiasEma (by simp); cases hm mNullFloor (by simp)
    cases hm mEventWt (by simp); cases hm mSlotRewire (by simp); cases hm mAdmit32 (by simp)
    cases hm mSelectTie (by simp); cases hm mOnceOnly (by simp); cases hm mStepWork (by simp)
    cases hm mEncode (by simp); cases hm mDecode (by simp); rfl
  · intro m hm f; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨{ baseModel with unitAct := f }, rfl⟩
    · exact ⟨{ baseModel with csluStep := f }, rfl⟩
    · exact ⟨{ baseModel with rtrlTrace := f }, rfl⟩
    · exact ⟨{ baseModel with slotScaleUpdate := f }, rfl⟩
    · exact ⟨{ baseModel with slotNormStep := f }, rfl⟩
    · exact ⟨{ baseModel with clampParam := f }, rfl⟩
    · exact ⟨{ baseModel with capScale := f }, rfl⟩
    · exact ⟨{ baseModel with debiasEma := f }, rfl⟩
    · exact ⟨{ baseModel with nullVarFloor := f }, rfl⟩
    · exact ⟨{ baseModel with eventWeight := f }, rfl⟩
    · exact ⟨{ baseModel with slotRewireEligible := f }, rfl⟩
    · exact ⟨{ baseModel with admitWord32 := f }, rfl⟩
    · exact ⟨{ baseModel with selectTie := f }, rfl⟩
    · exact ⟨{ baseModel with consumesOnceOnly := f }, rfl⟩
    · exact ⟨{ baseModel with stepWorkBound := f }, rfl⟩
    · exact ⟨{ baseModel with encodeState := f }, rfl⟩
    · exact ⟨{ baseModel with decodeState := f }, rfl⟩
  · rintro w ⟨m, hm, hig⟩ hw
    obtain ⟨⟨_, hAct, hStep, hRtrl⟩, ⟨hB2, hScale, hNorm, hClamp, hCap⟩,
      ⟨hP, hDeb, hNvf, _, _, hEwM, hRew⟩, ⟨_, hFin, hNonFin, _, hTie⟩,
      ⟨⟨_, hOnce⟩, hWork, hCod⟩⟩ := cslu_meets.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · have hlt := hAct.2.2.2.2.2.2.2.2 0 w.cfg.bvBound (by linarith [hAct.2.2.1]) hAct.2.2.1 le_rfl
      have : w.unitAct (.value, 0) = w.unitAct (.value, w.cfg.bvBound) := hig _ _; linarith
    · have h0 := hStep 0 0 1 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
      have h1 := hStep 0 1 1 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
      have : w.csluStep (0, 0, 1) = w.csluStep (0, 1, 1) := hig _ _; linarith
    · have h0 := hRtrl 0 0 0 le_rfl (by norm_num); have h1 := hRtrl 0 0 1 le_rfl (by norm_num)
      have : w.rtrlTrace (0, 0, 0) = w.rtrlTrace (0, 0, 1) := hig _ _; linarith
    · have h0 := hScale.2.1 0 le_rfl; have h1 := hScale.2.1 1 (by norm_num)
      have : w.slotScaleUpdate (0, 0) = w.slotScaleUpdate (1, 0) := hig _ _; linarith
    · have heps := hB2.2.2.2.2.2.1
      have h0 := (hNorm.2 0 0 le_rfl).2.2 (by simp) (by simp)
      rw [zero_div, mul_zero] at h0
      have h1 := (hNorm.2 w.cfg.epsSlot 0 le_rfl).2.2
        (by rw [zero_add, div_self (ne_of_gt heps)]; norm_num)
        (by rw [zero_add, div_self (ne_of_gt heps)])
      rw [zero_add, div_self (ne_of_gt heps), mul_one] at h1
      have : w.slotNormStep (0, 0) = w.slotNormStep (w.cfg.epsSlot, 0) := hig _ _; linarith [hB2.1]
    · have h0 := (hClamp .valBias 0).2.2 (by simp [Config.paramLo]; linarith [hAct.2.2.1])
        (by simp [Config.paramHi]; linarith [hAct.2.2.1])
      have h1 := (hClamp .valBias w.cfg.bvBound).2.2
        (by simp [Config.paramLo]; linarith [hAct.2.2.1]) (by simp [Config.paramHi])
      have : w.clampParam (.valBias, 0) = w.clampParam (.valBias, w.cfg.bvBound) := hig _ _
      linarith [hAct.2.2.1]
    · have h1 := (hCap 1 1 (by norm_num)).1 le_rfl
      have h2 := (hCap 2 1 (by norm_num)).2 (by norm_num)
      have : w.capScale (1, 1) = w.capScale (2, 1) := hig _ _; linarith
    · have h0 := (hDeb 0 1 0).1 (by norm_num); have h1 := (hDeb 1 1 0).1 (by norm_num)
      have : w.debiasEma (0, 1, 0) = w.debiasEma (1, 1, 0) := hig _ _; linarith
    · have h0 := hNvf 0 0 le_rfl le_rfl; have h1 := hNvf 1 0 (by norm_num) le_rfl
      simp only [maxRat] at h0 h1; have : w.nullVarFloor (0, 0) = w.nullVarFloor (1, 0) := hig _ _
      norm_num at h0 h1; linarith
    · have hlt := hEwM 0 1 0 le_rfl (by norm_num) le_rfl
      have : w.eventWeight (0, 0) = w.eventWeight (1, 0) := hig _ _; linarith
    · have ht : w.slotRewireEligible ⟨true, w.cfg.proposer.minSlotAge, 0, 0, 1⟩ = true :=
        (hRew _).mpr ⟨rfl, Nat.le_refl _, hP.2.2.2.2.2.2.2.2.1,
          by linarith [hP.2.2.2.2.2.2.2.2.2.1]⟩
      have heq := hig ⟨false, 0, 0, 0, 1⟩ ⟨true, w.cfg.proposer.minSlotAge, 0, 0, 1⟩
      exact Bool.noConfusion ((hRew _).mp (heq.trans ht)).1
    · have h1 := hFin 0x3f800000 (by decide); have h0 := hNonFin 0x7fc00000 (by decide)
      have heq : w.admitWord32 0x3f800000 = w.admitWord32 0x7fc00000 := hig _ _
      rw [h1, h0] at heq; exact absurd heq (by decide)
    · have ht : w.selectTie (0, 0) = true := (hTie 0 0).mpr ⟨by linarith, by linarith⟩
      have hle := ((hTie 0 (w.cfg.tieWindow + 1)).mp ((hig _ _).trans ht)).2; linarith
    · have ht : w.consumesOnceOnly [] = true := (hOnce []).mpr (fun _ h => nomatch h)
      have hf := (hOnce [⟨1, false⟩]).mp ((hig _ _).trans ht) ⟨1, false⟩ (by simp)
      exact absurd hf.1 (by decide)
    · let u0 := w.cfg.workCoeffObs * w.cfg.obsDim +
        w.cfg.workCoeffParam * w.cfg.paramCount + w.cfg.workConst
      have hlo := hWork.2.2.2.2.2.2.1 ⟨u0 + 1, 0, 0, 0⟩
      have hhi := hWork.2.2.2.2.2.2.2.2 ⟨0, 0, 0, 0⟩
      have heq : w.stepWorkBound ⟨0, 0, 0, 0⟩ = w.stepWorkBound ⟨u0 + 1, 0, 0, 0⟩ := hig _ _
      dsimp only [u0] at hlo hhi heq; omega
    · have h0 := (hCod.2.2.1 0 (by decide)).2; have h1 := (hCod.2.2.1 0x3f800000 (by decide)).2
      have heq : w.encodeState 0 = w.encodeState 0x3f800000 := hig _ _
      rw [heq, h1] at h0; exact absurd (Option.some.inj h0) (by decide)
    · have h0 := (hCod.2.2.1 0 (by decide)).2; have hn := hCod.2.2.2.2.1
      have heq : w.decodeState (w.encodeState 0) = w.decodeState [] := hig _ _
      rw [heq, hn] at h0; cases h0
def CsluFreedom (u v : Model) : Prop :=
  u.cfg.accumPrecision = .wide64 ∧ v.cfg.accumPrecision = .wide64 ∧
  u.cfg.replayPolicy = .onceOnlyNoReplay ∧ v.cfg.replayPolicy = .onceOnlyNoReplay ∧
  (∀ vOld, 0 ≤ vOld → u.slotScaleUpdate (vOld, 0) = vOld ∧ v.slotScaleUpdate (vOld, 0) = vOld) ∧
  (∀ s2e s2n, 0 ≤ s2e → 0 ≤ s2n → u.nullVarFloor (s2e, s2n) = v.nullVarFloor (s2e, s2n)) ∧
  u.admitWord32 = v.admitWord32 ∧ u.consumesOnceOnly = v.consumesOnceOnly ∧
  (u.cfg.proposer = v.cfg.proposer → u.slotRewireEligible = v.slotRewireEligible)
theorem cslu_o5_rel : O5 cslu (.rel CsluFreedom) := by
  refine (o5_correct _ _).mpr fun u v hu hv => ?_
  have hu' := cslu_meets.mp hu; have hv' := cslu_meets.mp hv
  refine ⟨hu'.2.2.2.1.1, hv'.2.2.2.1.1, hu'.2.2.2.2.1.1, hv'.2.2.2.2.1.1,
    fun x hx => ⟨hu'.2.1.2.1.2.1 x hx, hv'.2.1.2.1.2.1 x hx⟩,
    fun a b ha hb => by rw [hu'.2.2.1.2.2.1 a b ha hb, hv'.2.2.1.2.2.1 a b ha hb],
    funext fun b => by cases hb : isFiniteBits32 b with
      | false => rw [hu'.2.2.2.1.2.2.1 b hb, hv'.2.2.2.1.2.2.1 b hb]
      | true => rw [hu'.2.2.2.1.2.1 b hb, hv'.2.2.2.1.2.1 b hb],
    funext fun tr => Bool.eq_iff_iff.mpr (by rw [hu'.2.2.2.2.1.2 tr, hv'.2.2.2.2.1.2 tr]),
    fun hp => funext fun q => Bool.eq_iff_iff.mpr (by rw [hu'.2.2.1.2.2.2.2.2.2 q,
      hv'.2.2.1.2.2.2.2.2.2 q, hp])⟩
theorem cslu_o5_widest : O5 cslu .widest := o5_widest _
def fastDecayModel : Model :=
  { baseModel with cfg := { baseConfig with proposer := { baseProposer with trDecay := 1 / 50 } } }
theorem fastDecayModel_meets : cslu.Meets fastDecayModel :=
  proposerDecay_swap_meets baseModel_meets ⟨by norm_num, by norm_num⟩
    ⟨by simp only [baseProposer]; norm_num, by simp only [baseProposer]; norm_num⟩
    ⟨by simp only [baseProposer]; norm_num, by simp only [baseProposer]; norm_num⟩
theorem cslu_not_o5_eq : ¬ O5 cslu .eq :=
  not_o5_eq baseModel_meets fastDecayModel_meets fun h => by
    have := congrArg (fun w => w.cfg.proposer.trDecay) h
    simp only [baseModel, fastDecayModel, baseConfig, baseProposer] at this; norm_num at this
theorem cslu_pairs : ∀ c ∈ cslu.props, OPair (Pair.whole cslu c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr ⟨baseModel, trivial, fun _ => baseModel_meets.2 c hc⟩
def csluLatchPair : Pair Model :=
  ⟨Rat × Rat × Rat, fun x => -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧ -1 ≤ x.2.2 ∧ x.2.2 ≤ 1,
    fun x w => -1 ≤ w.csluStep x ∧ w.csluStep x ≤ 1⟩
theorem csluLatchPair_oPair : OPair csluLatchPair cslu.Meets :=
  oPair_of ⟨((0 : Rat), 0, 0), by simp [csluLatchPair]⟩ fun x hx =>
    ⟨baseModel, baseModel_meets, cslu_state_bounded baseModel_meets ⟨hx.1, hx.2.1⟩
      ⟨hx.2.2.1, hx.2.2.2.1⟩ ⟨hx.2.2.2.2.1, hx.2.2.2.2.2⟩⟩
def checkpointPair : Pair Model :=
  ⟨UInt32, fun w => isFiniteBits32 w = true,
    fun word m => (m.encodeState word).length ≤ m.cfg.maxStateBytes ∧
      m.decodeState (m.encodeState word) = some word⟩
theorem checkpointPair_oPair : OPair checkpointPair cslu.Meets :=
  oPair_of ⟨(0x3f800000 : UInt32), by unfold checkpointPair; decide⟩ fun word hw =>
    ⟨baseModel, baseModel_meets, (cslu_meets.mp baseModel_meets).2.2.2.2.2.2.2.2.1 word hw⟩
end AcornVerif.Intent.Cslu
