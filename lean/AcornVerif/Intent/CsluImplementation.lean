module

public import AcornVerif.Intent.CsluImplOps
public import AcornVerif.Intent.CsluImplScale
public import AcornVerif.Intent.CsluImplTwoStep
public import AcornVerif.Intent.Decisions

@[expose] public section

namespace AcornVerif.Intent.CsluImplementation

open LeanIntent Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.Intent.Cslu AcornVerif.Intent.Decisions
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.R2A2CapImplementation
open AcornVerif.Intent.R2A2CapImplementation.Internal
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)

abbrev CsluKernelFn : Type := Acorn.Cslu.CsluKernel

structure kernelValid (k : CsluKernelFn) : Prop where
  factoryCoupled : k.factory = mkCsluFactory k.ops k.proposerOps
  admitsAll : ∀ w : WireInterface, k.factory.admitInterface w = true
  workPos : ∀ w : WireInterface, 0 < (k.factory.envelope w).maxStepWorkUnits.toNat
  stepLegal : ∀ (w : WireInterface) (s : Acorn.Cslu.WireState w) (p : PolyPercept w.iface),
    PolyAction.Legal p.available (k.factory.step w s p).1
  initSizes :
    let s0 := k.factory.init csluProbeWire 0
    let c := s0.cfg
    s0.stepCount = 0 ∧ s0.prev = none ∧ s0.gtAccrualP0 = .zero ∧ s0.gtAccrualP1 = .zero ∧
      s0.sigmaR = .zero ∧
      s0.mem.params.bg.size = c.memUnits ∧
      s0.mem.params.bv.size = c.memUnits ∧
      s0.mem.params.wg.size = c.memUnits * c.sparseFanIn ∧
      s0.mem.params.wv.size = c.memUnits * c.sparseFanIn ∧
      s0.mem.wiring.inIdx.size = c.memUnits * c.sparseFanIn ∧
      (∀ u < c.memUnits, ∀ k < c.sparseFanIn,
        s0.mem.wiring.inIdx[u * c.sparseFanIn + k]? = (c.slotIndices[u]?.bind (·[k]?))) ∧
      s0.head.wBias.size = c.baseCfg.actCount ∧
      s0.memHead.wMem.size = c.baseCfg.actCount * c.memUnits
  stepProgress : ∀ (w : WireInterface) (s : Acorn.Cslu.WireState w) (p : PolyPercept w.iface),
    (k.factory.step w s p).2.stepCount = s.stepCount + 1 ∧
      (k.factory.step w s p).2.prev.isSome = true
  twoStepLearns :
    let s0 := k.factory.init csluProbeWire 0
    let s1 := (k.factory.step csluProbeWire s0 csluProbePercept0).2
    let s2 := (k.factory.step csluProbeWire s1 csluProbePercept1).2
    s2.head.wBias ≠ s1.head.wBias
  nonFiniteRewardSanitized :
    ∀ (w : WireInterface) (s : Acorn.Cslu.WireState w) (p : PolyPercept w.iface),
      Acorn.R2A2Cap.isFiniteBits32 p.reward.bits = false →
        k.factory.step w s p = k.factory.step w s { p with reward := .zero }
  admitWordExact : ∀ b : UInt32,
    k.ops.admitWord b = if Acorn.R2A2Cap.isFiniteBits32 b then b else 0
  unitActProps : ∀ z : Binary32,
    (k.ops.unitAct .gate z).Finite ∧
      0 ≤ numerical32 (k.ops.unitAct .gate z) ∧
      numerical32 (k.ops.unitAct .gate z) ≤ 1 ∧
      (k.ops.unitAct .value z).Finite ∧
      -1 ≤ numerical32 (k.ops.unitAct .value z) ∧
      numerical32 (k.ops.unitAct .value z) ≤ 1 ∧
      k.ops.unitAct .value .zero = .zero ∧
      (z.Finite →
        |(numerical32 (k.ops.unitAct .gate z) : ℝ) - realSigmoid (numerical32 z : ℝ)| ≤
          (2 : ℝ) ^ (-23 : Int)) ∧
      (z.Finite →
        |(numerical32 (k.ops.unitAct .value z) : ℝ) - realTanh (numerical32 z : ℝ)| ≤
          (2 : ℝ) ^ (-23 : Int))
  unitActGateOpen : ∀ z : Binary32, z.Finite →
    -6 ≤ numerical32 z → numerical32 z ≤ 4 →
      0 < numerical32 (k.ops.unitAct .gate z) ∧ numerical32 (k.ops.unitAct .gate z) < 1
  unitActStrictMono :
    numerical32 (k.ops.unitAct .value Binary32.one.negate) < 0 ∧
      0 < numerical32 (k.ops.unitAct .value Binary32.one) ∧
      numerical32 (k.ops.unitAct .gate defaultBgMin) < numerical32 (k.ops.unitAct .gate .zero) ∧
      numerical32 (k.ops.unitAct .gate .zero) < numerical32 (k.ops.unitAct .gate defaultBgMax)
  csluStepProps : ∀ hPrev g v : Binary32,
    (k.ops.csluStep hPrev g v).Finite ∧
      (hPrev.Finite → g.Finite → v.Finite →
        -1 ≤ numerical32 hPrev → numerical32 hPrev ≤ 1 →
        0 ≤ numerical32 g → numerical32 g ≤ 1 →
        -1 ≤ numerical32 v → numerical32 v ≤ 1 →
        -1 ≤ numerical32 (k.ops.csluStep hPrev g v) ∧
        numerical32 (k.ops.csluStep hPrev g v) ≤ 1 ∧
        |(numerical32 (k.ops.csluStep hPrev g v) : ℝ) -
          ((1 - (numerical32 g : ℝ)) * (numerical32 hPrev : ℝ) +
            (numerical32 g : ℝ) * (numerical32 v : ℝ))| ≤ 1 / 1000000) ∧
      (hPrev.Finite → v.Finite → -1 ≤ numerical32 hPrev → numerical32 hPrev ≤ 1 →
        -1 ≤ numerical32 v → numerical32 v ≤ 1 →
        numerical32 (k.ops.csluStep hPrev .zero v) = numerical32 hPrev ∧
        numerical32 (k.ops.csluStep hPrev Binary32.one v) = numerical32 v)
  rtrlTraceProps : ∀ ePrev g dLoc : Binary32,
    (k.ops.rtrlTrace ePrev g dLoc).Finite ∧
      (ePrev.Finite → g.Finite → dLoc.Finite →
        |numerical32 ePrev| ≤ 1024 →
        0 ≤ numerical32 g → numerical32 g ≤ 1 →
        |numerical32 dLoc| ≤ 1024 →
        |(numerical32 (k.ops.rtrlTrace ePrev g dLoc) : ℝ) -
          ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) +
            (numerical32 dLoc : ℝ))| ≤ 1 / 1000) ∧
      (ePrev.Finite → |numerical32 ePrev| ≤ 1024 →
        numerical32 (k.ops.rtrlTrace ePrev .zero .zero) = numerical32 ePrev) ∧
      (g.Finite → dLoc.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
        |numerical32 dLoc| ≤ 1024 →
        numerical32 (k.ops.rtrlTrace .zero g dLoc) = numerical32 dLoc)
  slotScaleZeroCFloor : ∀ cfg vOld ag,
    (k.ops.slotScaleUpdate cfg vOld ag).Finite ∧
      0 ≤ numerical32 (k.ops.slotScaleUpdate cfg vOld ag) ∧
      k.ops.slotScaleUpdate cfg vOld .zero = admitNonneg32 vOld ∧
      k.ops.slotScaleUpdate cfg vOld ⟨0x80000000⟩ = admitNonneg32 vOld ∧
      (vOld.Finite → 0 ≤ numerical32 vOld →
        numerical32 (k.ops.slotScaleUpdate cfg vOld .zero) = numerical32 vOld)
  slotScaleUniversal : ∀ cfg vOld ag,
    cfg.lv.Finite → 0 ≤ numerical32 cfg.lv → numerical32 cfg.lv ≤ 1 / 4 →
      cfg.epsSlot.Finite → 1 / 100000 ≤ numerical32 cfg.epsSlot →
      numerical32 cfg.epsSlot ≤ 1 →
      vOld.Finite → 0 ≤ numerical32 vOld → numerical32 vOld ≤ 1024 →
      ag.Finite → 0 ≤ numerical32 ag → numerical32 ag ≤ 1024 →
      let res := k.ops.slotScaleUpdate cfg vOld ag
      let v : ℝ := numerical32 vOld
      let a : ℝ := numerical32 ag
      let l : ℝ := numerical32 cfg.lv
      let e : ℝ := numerical32 cfg.epsSlot
      let lvEff : ℝ := 2 * l * a / (a + v + e)
      numerical32 ag ≤ numerical32 res ∧
        numerical32 res ≤ max (numerical32 vOld) (numerical32 ag) ∧
        |(numerical32 res : ℝ) - max a ((1 - lvEff) * v + lvEff * a)| ≤ 1 / 1000
  slotScaleWitnesses :
    let c := (k.factory.init csluProbeWire 0).cfg
    k.ops.slotScaleUpdate c ⟨0x3f000000⟩ Binary32.one = Binary32.one ∧
      (1 / 2 : ℚ) < numerical32 (k.ops.slotScaleUpdate c Binary32.one ⟨0x3f000000⟩) ∧
      numerical32 (k.ops.slotScaleUpdate c Binary32.one ⟨0x3f000000⟩) < 1 ∧
      numerical32 (k.ops.slotScaleUpdate { c with lv := ⟨0x3dcccccd⟩ }
        Binary32.one ⟨0x3f000000⟩) <
        numerical32 (k.ops.slotScaleUpdate c Binary32.one ⟨0x3f000000⟩)
  slotNormProps : ∀ gp vNew,
    let c := (k.factory.init csluProbeWire 0).cfg
    let res := k.ops.slotNormStep c gp vNew
    res.Finite ∧
      -numerical32 c.alphaRec ≤ numerical32 res ∧
      numerical32 res ≤ numerical32 c.alphaRec ∧
      k.ops.slotNormStep c .zero .zero = .zero ∧
      k.ops.slotNormStep c Binary32.one .zero = c.alphaRec ∧
      k.ops.slotNormStep c Binary32.one.negate .zero = c.alphaRec.negate ∧
      (gp.Finite → |numerical32 gp| ≤ 1024 →
        vNew.Finite → 0 ≤ numerical32 vNew → numerical32 vNew ≤ 1024 →
        let g : ℝ := numerical32 gp
        let v : ℝ := numerical32 vNew
        let e : ℝ := numerical32 c.epsSlot
        let ar : ℝ := numerical32 c.alphaRec
        (v + e + 1 / 1000000 ≤ g → numerical32 res = numerical32 c.alphaRec) ∧
        (g ≤ -(v + e + 1 / 1000000) → numerical32 res = -numerical32 c.alphaRec) ∧
        |(numerical32 res : ℝ) - ar * max (-1) (min 1 (g / (v + e)))| ≤ 1 / 100000)
  clampParamExact : ∀ (pk : Acorn.Cslu.ParamKind) (x : Binary32),
    let c := (k.factory.init csluProbeWire 0).cfg
    let lo := c.paramLo32 pk
    let hi := c.paramHi32 pk
    let res := k.ops.clampParam c pk x
    res.Finite ∧
      numerical32 lo ≤ numerical32 res ∧
      numerical32 res ≤ numerical32 hi ∧
      (x.Finite → numerical32 x < numerical32 lo → res = lo) ∧
      (x.Finite → numerical32 hi < numerical32 x → res = hi) ∧
      (x.Finite → numerical32 lo ≤ numerical32 x → numerical32 x ≤ numerical32 hi → res = x)
  capScaleProps : ∀ val lim : Binary32,
    (k.ops.capScale val lim).Finite ∧
      (val.Finite → lim.Finite → 0 < numerical32 lim →
        (numerical32 val ≤ numerical32 lim → k.ops.capScale val lim = Binary32.one) ∧
        (numerical32 lim < numerical32 val →
          0 ≤ numerical32 (k.ops.capScale val lim) ∧
          numerical32 (k.ops.capScale val lim) ≤ 1 ∧
          |(numerical32 (k.ops.capScale val lim) : ℝ) -
            (numerical32 lim : ℝ) / (numerical32 val : ℝ)| ≤ 1 / 1000000)) ∧
      k.ops.capScale ⟨0x41400000⟩ ⟨0x40c00000⟩ = ⟨0x3f000000⟩
  debiasEmaProps : ∀ ema mass fb : Binary32,
    (k.proposerOps.debiasEma ema mass fb).Finite ∧
      (mass.Finite → numerical32 mass ≤ 0 → k.proposerOps.debiasEma ema mass fb = admit32 fb) ∧
      (ema.Finite → mass.Finite → 0 < numerical32 mass →
        |numerical32 ema / numerical32 mass| ≤ 1024 →
        |(numerical32 (k.proposerOps.debiasEma ema mass fb) : ℝ) -
          (numerical32 ema : ℝ) / (numerical32 mass : ℝ)| ≤ 1 / 1000) ∧
      k.proposerOps.debiasEma Binary32.one ⟨0x3f000000⟩ .zero = ⟨0x40000000⟩
  nullVarFloorProps : ∀ a b : Binary32,
    (k.proposerOps.nullVarFloor a b).Finite ∧
      0 ≤ numerical32 (k.proposerOps.nullVarFloor a b) ∧
      (a.Finite → 0 ≤ numerical32 a → b.Finite → 0 ≤ numerical32 b →
        numerical32 (k.proposerOps.nullVarFloor a b) = max (numerical32 a) (numerical32 b))
  eventWeightProps : ∀ pol e x2,
    (k.proposerOps.eventWeight pol e x2).Finite ∧
      0 ≤ numerical32 (k.proposerOps.eventWeight pol e x2) ∧
      numerical32 (k.proposerOps.eventWeight pol e x2) ≤ 1 ∧
      k.proposerOps.eventWeight pol .zero x2 = .zero
  eventWeightApproxMono :
    let c := (k.factory.init csluProbeWire 0).cfg
    (∀ e x2 : Binary32, e.Finite → 0 ≤ numerical32 e → numerical32 e ≤ 1024 →
      x2.Finite → 0 ≤ numerical32 x2 → numerical32 x2 ≤ 1024 →
      |(numerical32 (k.proposerOps.eventWeight c.proposer e x2) : ℝ) -
        (numerical32 e : ℝ) / ((numerical32 e : ℝ) + (numerical32 x2 : ℝ) +
          (numerical32 c.proposer.energyEps : ℝ))| ≤ 1 / 10000) ∧
    numerical32 (k.proposerOps.eventWeight c.proposer ⟨0x3f000000⟩ Binary32.one) <
      numerical32 (k.proposerOps.eventWeight c.proposer Binary32.one Binary32.one)
  slotRewireIff : ∀ q : SlotQuery32,
    let c := (k.factory.init csluProbeWire 0).cfg
    q.slotUtil.Finite → q.currentChanScore.Finite → q.candChanScore.Finite →
      (c.proposer.evictRatio.mul q.candChanScore).Finite →
      (k.proposerOps.slotRewireEligible c.proposer q = true ↔
        q.proposalReady = true ∧
          c.proposer.minSlotAge ≤ q.slotAge ∧
          numerical32 q.slotUtil < numerical32 c.proposer.slotUtilCeiling ∧
          numerical32 q.currentChanScore <
            numerical32 (c.proposer.evictRatio.mul q.candChanScore))
  selectTieIff : ∀ q qMax : Binary32,
    let c := (k.factory.init csluProbeWire 0).cfg
    q.Finite → qMax.Finite →
      (k.ops.selectTie c q qMax = true ↔
        (qMax.sub q).Finite ∧
        -(numerical32 c.baseCfg.tieWindow) ≤ numerical32 (qMax.sub q) ∧
        numerical32 (qMax.sub q) ≤ numerical32 c.baseCfg.tieWindow)
  selectTieNonFiniteFalse : ∀ q qMax : Binary32,
    let c := (k.factory.init csluProbeWire 0).cfg
    (¬ q.Finite ∨ ¬ qMax.Finite) → k.ops.selectTie c q qMax = false

noncomputable def csluView (k : CsluKernelFn) : AcornVerif.Intent.Cslu.Model :=
  let s0 := k.factory.init csluProbeWire 0
  let c := s0.cfg
  let ok := @decide (kernelValid k) (Classical.propDecidable _)
  let cfgM : AcornVerif.Intent.Cslu.Config :=
    { obsDim := c.baseCfg.obsDim
      memUnits := c.memUnits
      sparseFanIn := c.sparseFanIn
      adaptSlots := c.adaptSlots
      actCount := c.baseCfg.actCount
      slotIndices := c.slotIndices
      bgMin := numerical32 c.bgMin
      bgMax := numerical32 c.bgMax
      bvBound := numerical32 c.bvBound
      gateL2Max := numerical32 c.gateL2Max
      valL2Max := numerical32 c.valL2Max
      weightBound := numerical32 c.baseCfg.weightBound
      alphaRec := numerical32 c.alphaRec
      etaRec := numerical32 c.etaRec
      lv := numerical32 c.lv
      epsSlot := numerical32 c.epsSlot
      tieWindow := numerical32 c.baseCfg.tieWindow
      accumPrecision := .wide64
      replayPolicy := .onceOnlyNoReplay
      workCoeffTok := 2
      workCoeffScal := 2
      workCoeffAct := 2000
      workCoeffObs := 32
      workCoeffParam := 24
      workConst := if ok then (k.factory.envelope csluProbeWire).maxStepWorkUnits.toNat else 0
      maxStateBytes := csluMaxEnvelopeBytes csluProbeWire
      schemaTag := csluSchemaTag
      proposer :=
        { trDecay := numerical32 c.proposer.trDecay
          varDecay := numerical32 c.proposer.varDecay
          tdEmaRate := numerical32 c.proposer.tdEmaRate
          energyEps := numerical32 c.proposer.energyEps
          minSlotAge := c.proposer.minSlotAge
          slotUtilCeiling := numerical32 c.proposer.slotUtilCeiling
          evictRatio := numerical32 c.proposer.evictRatio
          minProposalScore := numerical32 c.proposer.minProposalScore } }
  { cfg := cfgM
    unitAct := fun (ak, z) =>
      match ak with
      | .gate => (1 + squashUnit z) / 2
      | .value => squashUnit z
    csluStep := fun (hPrev, g, v) => (1 - g) * hPrev + g * v
    rtrlTrace := fun (ePrev, g, dLoc) => (1 - g) * ePrev + dLoc
    slotScaleUpdate := fun (vOld, ag) => baseSlotScale cfgM.lv cfgM.epsSlot vOld ag
    slotNormStep := fun (gp, vNew) =>
      cfgM.alphaRec * clampRat (-1) 1 (gp / (maxZero vNew + cfgM.epsSlot))
    clampParam := fun (pk, x) => clampRat (cfgM.paramLo pk) (cfgM.paramHi pk) x
    capScale := fun (val, lim) => if val ≤ lim then 1 else lim / val
    debiasEma := fun (ema, mass, fb) => if 0 < mass then ema / mass else fb
    nullVarFloor := fun (s2Emp, s2Null) => maxRat s2Emp s2Null
    eventWeight := fun (e, x2) =>
      maxZero e / (maxZero e + maxZero x2 + cfgM.proposer.energyEps)
    slotRewireEligible := fun q =>
      q.proposalReady && decide (cfgM.proposer.minSlotAge ≤ q.slotAge) &&
        decide (q.slotUtil < cfgM.proposer.slotUtilCeiling) &&
        decide (q.currentChanScore < cfgM.proposer.evictRatio * q.candChanScore)
    admitWord32 := if ok then k.ops.admitWord else fun b => b
    selectTie := fun (q, qMax) =>
      decide (-cfgM.tieWindow ≤ qMax - q ∧ qMax - q ≤ cfgM.tieWindow)
    consumesOnceOnly := fun tr => tr.all fun e => decide (e.datumLag = 0) && !e.isReset
    stepWorkBound := fun q => Acorn.Cslu.defaultUnitWork q.maxTokens q.maxScalars q.actCount
    encodeState := encodeU32
    decodeState := decodeU32 }

private theorem csluProbePercept_blank_mask (rew : Binary32)
    (i : Fin csluProbeWire.iface.maxScalars) :
    (AcornVerif.OnceOnly.rewardPercept csluProbeWire.iface rew).obs.scalarMask.get i = false := by
  simp only [AcornVerif.OnceOnly.rewardPercept, AcornVerif.OnceOnly.blankObs,
    Vector.get, Vector.toArray_replicate, Array.getElem_replicate]

theorem csluKernel_valid : kernelValid csluKernel := by
  rcases csluKernel_fields with ⟨hCoup, hF, hOps, hPOps⟩
  refine
    { factoryCoupled := hCoup
      admitsAll := by rw [hF]; exact csluWireFactory_admitInterface_eq
      workPos := by
        intro w
        rw [hF, csluWireFactory_envelope_eq]
        unfold csluEnvelope Acorn.Cslu.Config.forWire Acorn.Cslu.defaultUnitWork
        have hBound : 2 * (w.iface.maxTokens + w.iface.maxScalars) +
            2000 * w.iface.maxActions.word.toNat + 50000 < 2 ^ 64 := by
          have h1 : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
          have h2 : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
          have h3 : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
          unfold Acorn.Wire.maxWireTokens at h1
          unfold Acorn.Wire.maxWireScalars at h2
          unfold Acorn.Wire.maxWireActions at h3
          omega
        change 0 < (UInt64.ofNat (2 * (w.iface.maxTokens + w.iface.maxScalars) +
          2000 * w.iface.maxActions.word.toNat + 50000)).toNat
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hBound]
        omega
      stepLegal := by rw [hF]; exact csluWireFactory_legal
      initSizes := by
        dsimp only
        have hSz := CsluState.initialWith_sizes defaultCsluOps csluProbeWire
          (Acorn.Cslu.Config.forWire csluProbeWire) 0
        have hCpl := forWire_slotIndices_coupled csluProbeWire 0
        rw [hF]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCpl, ?_, ?_⟩
        · rw [csluWireFactory_init_eq, CsluState.initial]; exact hSz.1
        · rw [csluWireFactory_init_eq, CsluState.initial]; exact hSz.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial]; exact hSz.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial]; exact hSz.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial]; exact hSz.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.2.2.2.2.1
        · rw [csluWireFactory_init_eq, CsluState.initial, CsluState.initialWith_cfg]
          exact hSz.2.2.2.2.2.2.2.2.2.2.2
      stepProgress := by
        intro w s p
        rw [hF, csluWireFactory_step_eq]
        exact ⟨csluStep_stepCount w s p, csluStep_prev_isSome w s p⟩
      twoStepLearns := by
        dsimp only
        rw [hF]
        exact csluWireFactory_twoStep_wBias_changes csluProbeWire 0
          csluProbePercept0 csluProbePercept1 rfl
          (csluProbePercept_blank_mask Binary32.zero) rfl
          (csluProbePercept_blank_mask Binary32.one) rfl
      nonFiniteRewardSanitized := by
        intro w s p hNonFin
        rw [hF, csluWireFactory_step_eq, csluWireFactory_step_eq]
        exact csluStep_nonfinite_reward_eq w s p hNonFin
      admitWordExact := by intro b; rw [hOps]; rfl
      unitActProps := by intro z; rw [hOps]; exact unitAct32_props z
      unitActGateOpen := by
        intro z hz hLo hHi; rw [hOps]; exact unitAct32_gate_open_on_bias_range z hz hLo hHi
      unitActStrictMono := by rw [hOps]; exact unitAct32_strictMono_witness
      csluStepProps := by intro hPrev g v; rw [hOps]; exact csluStep32_props hPrev g v
      rtrlTraceProps := by intro ePrev g dLoc; rw [hOps]; exact rtrlTrace32_props ePrev g dLoc
      slotScaleZeroCFloor := by
        intro cfg vOld ag; rw [hOps]; exact slotScaleUpdate32_props cfg vOld ag
      slotScaleUniversal := by
        intro cfg vOld ag hlF hl0 hlHi heF heLo heHi hv hv0 hvHi ha ha0 haHi
        rw [hOps]
        exact slotScaleUpdate32_universal cfg vOld ag hlF hl0 hlHi heF heLo heHi
          hv hv0 hvHi ha ha0 haHi
      slotScaleWitnesses := by
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hOps]
        dsimp only [defaultCsluOps]
        exact slotScaleUpdate32_witnesses csluProbeWire
      slotNormProps := by
        intro gp vNew
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hOps]
        have hP := slotNormStep32_props csluProbeWire gp vNew
        refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2, ?_⟩
        intro hg hgB hv hv0 hvHi
        exact slotNormStep32_universal csluProbeWire gp vNew hg hgB hv hv0 hvHi
      clampParamExact := by
        intro pk x
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hOps]
        exact clampParam32_exact csluProbeWire pk x
      capScaleProps := by intro val lim; rw [hOps]; exact capScale32_props val lim
      debiasEmaProps := by intro ema mass fb; rw [hPOps]; exact debiasEma32_props ema mass fb
      nullVarFloorProps := by intro a b; rw [hPOps]; exact nullVarFloor32_props a b
      eventWeightProps := by intro pol e x2; rw [hPOps]; exact eventWeight32_props pol e x2
      eventWeightApproxMono := by
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hPOps]
        exact eventWeight32_approx_and_mono
      slotRewireIff := by
        intro q
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hPOps]
        exact slotRewireEligible32_iff q
      selectTieIff := by
        intro q qMax
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hOps]
        exact selectTieCslu32_iff csluProbeWire q qMax
      selectTieNonFiniteFalse := by
        intro q qMax
        dsimp only
        rw [hF, csluWireFactory_init_cfg, hOps]
        exact selectTieCslu32_nonfinite_false csluProbeWire q qMax }

theorem admitWord32_exact_linkage (b : UInt32) :
    (csluView csluKernel).admitWord32 b = Acorn.R2A2Cap.admitWord32 b := by
  unfold csluView
  have hOk : @decide (kernelValid csluKernel) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) csluKernel_valid
  simp only [hOk, ↓reduceIte, csluKernel_fields.2.2.1]
  rfl

theorem csluKernel_meets_cslu :
    csluDeliverable.record.Meets (csluView csluKernel) := by
  change cslu.Meets (csluView csluKernel)
  have hOk : @decide (kernelValid csluKernel) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) csluKernel_valid
  have hFac : csluKernel.factory = csluWireFactory := csluKernel_fields.2.1
  have hCfg : (csluKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire := by
    rw [hFac, csluWireFactory_init_cfg]
  have hMaxEnv : csluMaxEnvelopeBytes csluProbeWire = 27624 := by
    rw [csluMaxEnvelopeBytes_eq]; rfl
  refine cslu_meets.mpr ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · have hSlot := buildSlotIndices_valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; decide
    · simp only [csluView]
      rw [hCfg]
      simp only [Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire,
        csluProbeWire, probeWire]
      decide
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire]; exact hSlot.1
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire]
      exact hSlot.2
  · refine ⟨?_, ?_, ?_,
      fun z => by
        have := squashUnit_strictBounds z; simp only [csluView]; constructor <;> linarith,
      fun z _ _ => by
        have := squashUnit_strictBounds z; simp only [csluView]; constructor <;> linarith,
      fun _ _ _ h _ => by simp only [csluView]; linarith [squashUnit_strictMono h],
      fun z => by
        have := squashUnit_strictBounds z; simp only [csluView]; constructor <;> linarith,
      by simp [csluView, squashUnit, absRat],
      fun _ _ _ h _ => squashUnit_strictMono h⟩
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, defaultBgMin_val]; norm_num
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, defaultBgMax_val]; norm_num
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, defaultBvBound_val]; norm_num
  · exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire,
      defaultAlphaRec_val, defaultEtaRec_val, defaultLambdaV_val, defaultEpsSlot_val,
      defaultGateL2Max_val, defaultValL2Max_val, defaultWeightBound_val]
    norm_num
  · simp only [csluView, hCfg]
    exact baseSlotScale_props
      (by simp only [Acorn.Cslu.Config.forWire, defaultLambdaV_val]; norm_num)
      (by simp only [Acorn.Cslu.Config.forWire, defaultLambdaV_val]; norm_num)
      (by simp only [Acorn.Cslu.Config.forWire, defaultEpsSlot_val]; norm_num)
  · have hAr : (0 : Rat) < numerical32 (Acorn.Cslu.Config.forWire csluProbeWire).alphaRec := by
      simp only [Acorn.Cslu.Config.forWire, defaultAlphaRec_val]; norm_num
    refine ⟨fun gp vNew => ?_, fun gp vNew hv => ?_⟩
    · have hb := clampRat_bounds (lo := (-1 : Rat)) (hi := 1) (by norm_num)
        (gp / (maxZero vNew + numerical32 (Acorn.Cslu.Config.forWire csluProbeWire).epsSlot))
      simp only [csluView, hCfg]
      constructor <;> nlinarith
    · have hmz : maxZero vNew = vNew := ite_eq_left hv
      have hs := clampRat_spec (lo := (-1 : Rat)) (hi := 1) (by norm_num)
        (gp / (vNew + numerical32 (Acorn.Cslu.Config.forWire csluProbeWire).epsSlot))
      simp only [csluView, hCfg, hmz]
      exact ⟨fun h => by rw [hs.1 h, mul_neg_one],
        fun h => by rw [hs.2.1 h, mul_one],
        fun h1 h2 => by rw [hs.2.2 h1 h2]⟩
  · refine ⟨fun pk x => ?_, fun val lim _ => ⟨fun h => by simp [csluView, h],
        fun h => by simp [csluView, not_le.mpr h]⟩⟩
    simp only [csluView, hCfg]
    refine clampRat_spec ?_ x
    cases pk <;> simp only [AcornVerif.Intent.Cslu.Config.paramLo,
      AcornVerif.Intent.Cslu.Config.paramHi, Acorn.Cslu.Config.forWire,
      Acorn.R2A2Cap.Config.forWire, defaultBgMin_val, defaultBgMax_val,
      defaultBvBound_val, defaultWeightBound_val] <;> norm_num
  · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, defaultProposerPolicy,
      defaultTrDecay_val, defaultVarDecay_val, defaultTdEmaRate_val, defaultEnergyEps_val,
      defaultSlotUtilCeiling_val, defaultEvictRatio_val, defaultMinProposalScore_val]
    norm_num
  · have hEpsPos :
        (0 : Rat) < numerical32 (Acorn.Cslu.Config.forWire csluProbeWire).proposer.energyEps := by
      simp only [Acorn.Cslu.Config.forWire, defaultProposerPolicy, defaultEnergyEps_val]; norm_num
    refine ⟨fun ema mass fb => ⟨fun h => by simp [csluView, h],
        fun h => by simp [csluView, not_lt.mpr h]⟩,
      fun _ _ _ _ => rfl,
      fun e x2 he hx => by
        simp only [csluView, hCfg, maxZero, he, hx, ↓reduceIte]
        have hd : 0 < e + x2 +
            numerical32 (Acorn.Cslu.Config.forWire csluProbeWire).proposer.energyEps := by
          linarith
        exact ⟨div_nonneg he (le_of_lt hd), (div_le_iff₀ hd).mpr (by linarith)⟩,
      fun x2 hx => by simp [csluView, maxZero, hx],
      fun e₁ e₂ x2 h1 hlt hx => by
        have h2 : 0 ≤ e₂ := by linarith
        simp only [csluView, hCfg, maxZero, h1, h2, hx, ↓reduceIte]
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith,
      fun q => by simp [csluView, Bool.and_eq_true, decide_eq_true_eq, and_assoc]⟩
  · refine ⟨rfl, fun b hb => ?_, fun b hb => ?_, ?_, fun q qMax => by
        simp only [csluView, withinWindow, decide_eq_true_eq]⟩
    · rw [admitWord32_exact_linkage]
      unfold Acorn.R2A2Cap.admitWord32
      rw [cslu_isFiniteBits32_eq_spec, ite_eq_left hb]
    · rw [admitWord32_exact_linkage]
      unfold Acorn.R2A2Cap.admitWord32
      rw [cslu_isFiniteBits32_eq_spec, ite_eq_right (by rw [hb]; decide)]
    · simp only [csluView, hCfg, Acorn.Cslu.Config.forWire, Acorn.R2A2Cap.Config.forWire,
        defaultTieWindow_val]
      norm_num
  · exact ⟨rfl, fun tr => by simp [csluView, List.all_eq_true, Bool.and_eq_true]⟩
  · have hWc : (csluView csluKernel).cfg.workConst = 54012 := by
      simp only [csluView, hOk, ↓reduceIte, hFac, csluWireFactory_envelope_eq, csluEnvelope,
        Acorn.Cslu.Config.forWire, Acorn.Cslu.defaultUnitWork, csluProbeWire, probeWire]
      decide
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      by rw [hWc]; decide,
      fun q => by simp only [csluView, Acorn.Cslu.defaultUnitWork]; omega,
      fun q₁ q₂ h1 h2 h3 => by simp [csluView, Acorn.Cslu.defaultUnitWork, h1, h2, h3],
      fun q => by
        rw [hWc]
        simp only [csluView, hCfg, Acorn.Cslu.defaultUnitWork, Acorn.Cslu.Config.forWire,
          Acorn.R2A2Cap.Config.forWire, AcornVerif.Intent.Cslu.Config.paramCount]
        omega⟩
  · refine ⟨by simp only [csluView, hMaxEnv]; decide,
      by simp only [csluView, csluSchemaTag]; decide,
      fun word hw => ⟨by
        simp only [csluView, encodeU32, hMaxEnv, List.length_cons, List.length_nil]
        decide, decodeU32_encodeU32 hw⟩,
      fun _ _ _ h he => decodeU32_append h he, rfl,
      fun _ hbs => decodeU32_oversized (by simp only [csluView, hMaxEnv] at hbs; omega),
      fun _ _ h =>
        let ⟨hf, hl⟩ := decodeU32_some h
        ⟨hf, by simp only [csluView, hMaxEnv]; omega⟩⟩

theorem csluView_refutes_of_not_valid (k : CsluKernelFn) (hInv : ¬ kernelValid k) :
    ¬ csluDeliverable.record.Meets (csluView k) := by
  intro hMeets
  have hWorkConst := (cslu_meets.mp hMeets).2.2.2.2.2.1.2.2.2.2.2.1
  have hF : @decide (kernelValid k) (Classical.propDecidable _) = false :=
    @decide_eq_false _ (Classical.propDecidable _) hInv
  simp only [csluView, hF, Bool.false_eq_true, ↓reduceIte] at hWorkConst
  exact Nat.lt_irrefl 0 hWorkConst

def mkKernel (ops : CsluOps) (pOps : ProposerOps := defaultProposerOps) : CsluKernelFn where
  ops := ops
  proposerOps := pOps
  factory := mkCsluFactory ops pOps

def lobotomizedStubFactory : PolyWireFactory Acorn.Cslu.WireState where
  agentId := csluAgentId
  buildId := csluBuildId
  envelope := csluEnvelope
  admitInterface _ := true
  init w seed :=
    { cfg := Acorn.Cslu.Config.forWire w
      baseSeed := seed
      actRng := Acorn.Rng.Xoshiro256.seed seed
      stepCount := 0
      gtAccrualP0 := .zero
      gtAccrualP1 := .zero
      sigmaR := .zero
      sparse := { valW := #[], valB := #[], gateW := #[], gateB := #[], vSp := #[] }
      cross := { pool1ValIdx := #[], gateWMem := #[], crossBound := #[], bankResetCnt := #[] }
      head :=
        { wLin := #[], betaLin := #[], hLin := #[], vLin := #[],
          wNl := #[], betaNl := #[], hNl := #[], vNl := #[],
          wBias := #[], betaBias := #[], hBias := #[], vBias := #[] }
      memHead := { wMem := #[], betaMem := #[], hMem := #[], vMem := #[] }
      stats := { fMean := #[], fVar := #[], rankUtil := #[], unitAge := #[] }
      mem :=
        { params := { bg := #[], bv := #[], wg := #[], wv := #[] }
          dyn :=
            { hCur := #[], hPrev := #[], hMean := #[], hVar := #[],
              recUtil := #[], recAge := #[] }
          traces :=
            { eBg := #[], eBv := #[], eWg := #[], eWv := #[],
              vBg := #[], vBv := #[], vWg := #[], vWv := #[] }
          wiring := { inIdx := #[], slotUtil := #[], slotAge := #[], recResetCnt := #[] } }
      prop := initProposerState 0 0
      prev := none }
  step w s _ := (⟨0, w.iface.maxActions.positive⟩, s)

def lobotomizedStubKernel : CsluKernelFn :=
  { csluKernel with factory := lobotomizedStubFactory }

def noOpFactory : PolyWireFactory Acorn.Cslu.WireState where
  agentId := csluAgentId
  buildId := csluBuildId
  envelope := csluEnvelope
  admitInterface _ := true
  init := csluWireInit
  step _ s percept := (percept.available.firstLegal, s)

def noOpFactoryKernel : CsluKernelFn :=
  { csluKernel with factory := noOpFactory }

def fakeMinimalFactory : PolyWireFactory Acorn.Cslu.WireState where
  agentId := csluAgentId
  buildId := csluBuildId
  envelope := csluEnvelope
  admitInterface _ := true
  init := csluWireFactory.init
  step w s p :=
    let hd :=
      if s.prev.isSome && p.reward == Binary32.one then
        { s.head with wBias := Array.replicate w.iface.maxActions.word.toNat Binary32.one }
      else s.head
    (p.available.firstLegal,
      { s with
        stepCount := s.stepCount + 1
        head := hd
        prev := some
          { base :=
              { obs := #[], feats := #[], pPre := #[], qPre := #[],
                action := p.available.firstLegal, qVal := .zero }
            prevH := #[] } })

def mismatchedFactoryKernel : CsluKernelFn :=
  { ops := defaultCsluOps, proposerOps := defaultProposerOps, factory := fakeMinimalFactory }

def cFloorLeakKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotScaleUpdate := fun cfg vOld ag =>
        if admitNonneg32 ag == .zero then
          admitNonneg32 ((⟨0x3f7d70a4⟩ : Binary32).mul (admitNonneg32 vOld))
        else slotScaleUpdate32 cfg vOld ag }

def instantDropScaleKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotScaleUpdate := fun _ vOld ag =>
        let a := admitNonneg32 ag
        if a == .zero then admitNonneg32 vOld else a }

def frozenScaleKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotScaleUpdate := fun _ vOld ag =>
        let v := admitNonneg32 vOld
        let a := admitNonneg32 ag
        if v.less a then a else v }

def hardcodedLvScaleKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotScaleUpdate := fun cfg vOld ag =>
        slotScaleUpdate32 { cfg with lv := defaultLambdaV } vOld ag }

def noRtrlKernel : CsluKernelFn :=
  mkKernel { defaultCsluOps with rtrlTrace := fun _ _ dLoc => admit32 dLoc }

def noGateKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      unitAct := fun k z =>
        match k with
        | .gate => Binary32.one
        | .value => unitAct32 .value z }

def unboundedBiasKernel : CsluKernelFn :=
  mkKernel { defaultCsluOps with clampParam := fun _ _ x => admit32 x }

def noDebiasKernel : CsluKernelFn :=
  mkKernel defaultCsluOps { defaultProposerOps with debiasEma := fun ema _ _ => admit32 ema }

def noNullFloorKernel : CsluKernelFn :=
  mkKernel defaultCsluOps
    { defaultProposerOps with nullVarFloor := fun s2Emp _ => admitNonneg32 s2Emp }

def badSlotRewireKernel : CsluKernelFn :=
  mkKernel defaultCsluOps
    { defaultProposerOps with
      slotRewireEligible := fun pol q =>
        q.proposalReady &&
          (admit32 q.slotUtil).less pol.slotUtilCeiling &&
          (admit32 q.currentChanScore).less
            (admit32 (pol.evictRatio.mul (admit32 q.candChanScore))) }

def nanPassKernel : CsluKernelFn :=
  mkKernel { defaultCsluOps with admitWord := fun b => b }

def badTieWindowKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      selectTie := fun cfg q qMax =>
        let diff := admit32 ((admit32 qMax).sub (admit32 q))
        !diff.less cfg.baseCfg.tieWindow.negate && !cfg.baseCfg.tieWindow.less diff }

def zeroWorkEnvelopeKernel : CsluKernelFn :=
  { csluKernel with factory := { csluWireFactory with envelope := fun _ => ⟨0, 0⟩ } }

def dupSlotCfg (w : WireInterface) : Acorn.Cslu.Config :=
  { Acorn.Cslu.Config.forWire w with
    slotIndices := List.replicate 16 (List.replicate 16 0) }

def duplicateSlotIndicesKernel : CsluKernelFn :=
  { csluKernel with
    factory :=
      { csluWireFactory with
        init := fun w seed => CsluState.initial w (dupSlotCfg w) seed } }

def unweightedStepScaleKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotScaleUpdate := fun cfg vOld ag =>
        let v := admitNonneg32 vOld
        let a := admitNonneg32 ag
        if a == .zero then v
        else
          let v64 := Conversion.widen v
          let a64 := Conversion.widen a
          let lv64 := Conversion.widen (admitNonneg32 cfg.lv)
          let om := PortableTrig.one64.sub lv64
          let vDec := (om.mul v64).add (lv64.mul a64)
          let vNew := if vDec.less a64 then a64 else vDec
          admitNonneg32 (Conversion.narrow vNew) }

def signOnlyNormStepKernel : CsluKernelFn :=
  mkKernel
    { defaultCsluOps with
      slotNormStep := fun cfg gp _ =>
        let g := admit32 gp
        if g == .zero then .zero
        else if g.less .zero then (admitNonneg32 cfg.alphaRec).negate
        else admitNonneg32 cfg.alphaRec }

theorem csluView_refutes_lobotomizedStub :
    ¬ csluDeliverable.record.Meets (csluView lobotomizedStubKernel) := by
  refine csluView_refutes_of_not_valid lobotomizedStubKernel ?_
  intro hVal
  have hSz := hVal.initSizes.2.2.2.2.2.1
  change (0 : Nat) = 16 at hSz
  exact absurd hSz (by decide)

theorem csluView_refutes_noOpFactory :
    ¬ csluDeliverable.record.Meets (csluView noOpFactoryKernel) := by
  refine csluView_refutes_of_not_valid noOpFactoryKernel ?_
  intro hVal
  exact hVal.twoStepLearns rfl

theorem csluView_refutes_mismatchedFactory :
    ¬ csluDeliverable.record.Meets (csluView mismatchedFactoryKernel) := by
  refine csluView_refutes_of_not_valid mismatchedFactoryKernel ?_
  intro hVal
  have hEq : fakeMinimalFactory = csluWireFactory :=
    hVal.factoryCoupled.trans csluWireFactory_eq_mk.symm
  have hObs := congrArg (fun f : PolyWireFactory Acorn.Cslu.WireState =>
    (f.step csluProbeWire (csluWireFactory.init csluProbeWire 0)
      csluProbePercept0).2.prev.map (·.base.obs.size)) hEq
  have hLhs : (fakeMinimalFactory.step csluProbeWire (csluWireFactory.init csluProbeWire 0)
      csluProbePercept0).2.prev.map (·.base.obs.size) = some 0 := rfl
  have hRhs : (csluWireFactory.step csluProbeWire (csluWireFactory.init csluProbeWire 0)
      csluProbePercept0).2.prev.map (·.base.obs.size) = some 64 := by
    rw [csluWireFactory_step_eq]
    have hSz := csluStep_prev_obs_size csluProbeWire (csluWireFactory.init csluProbeWire 0)
      csluProbePercept0
    rw [csluWireFactory_init_cfg] at hSz
    exact hSz
  rw [hLhs, hRhs] at hObs
  exact absurd (Option.some.inj hObs) (by decide)

theorem csluView_refutes_cFloorLeak :
    ¬ csluDeliverable.record.Meets (csluView cFloorLeakKernel) := by
  refine csluView_refutes_of_not_valid cFloorLeakKernel ?_
  intro hVal
  have hEq := (hVal.slotScaleZeroCFloor (Acorn.Cslu.Config.forWire csluProbeWire)
    Binary32.one .zero).2.2.1
  dsimp only [cFloorLeakKernel, mkKernel] at hEq
  have hCond : (admitNonneg32 Binary32.zero == Binary32.zero) = true := by decide
  rw [hCond, ite_eq_left rfl] at hEq
  exact absurd hEq (by decide)

theorem csluView_refutes_instantDropScale :
    ¬ csluDeliverable.record.Meets (csluView instantDropScaleKernel) := by
  refine csluView_refutes_of_not_valid instantDropScaleKernel ?_
  intro hVal
  have hLt := hVal.slotScaleWitnesses.2.1
  have hValEq : instantDropScaleKernel.ops.slotScaleUpdate
      (instantDropScaleKernel.factory.init csluProbeWire 0).cfg Binary32.one ⟨0x3f000000⟩ =
      ⟨0x3f000000⟩ := by
    change (if admitNonneg32 ⟨0x3f000000⟩ == .zero then admitNonneg32 Binary32.one
      else admitNonneg32 ⟨0x3f000000⟩) = ⟨0x3f000000⟩
    decide
  rw [hValEq] at hLt
  have hHalf : numerical32 (⟨0x3f000000⟩ : Binary32) = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  rw [hHalf] at hLt
  exact lt_irrefl _ hLt

theorem csluView_refutes_frozenScale :
    ¬ csluDeliverable.record.Meets (csluView frozenScaleKernel) := by
  refine csluView_refutes_of_not_valid frozenScaleKernel ?_
  intro hVal
  have hLt := hVal.slotScaleWitnesses.2.2.1
  have hValEq : frozenScaleKernel.ops.slotScaleUpdate
      (frozenScaleKernel.factory.init csluProbeWire 0).cfg Binary32.one ⟨0x3f000000⟩ =
      Binary32.one := by
    change (if (admitNonneg32 Binary32.one).less (admitNonneg32 ⟨0x3f000000⟩) then
      admitNonneg32 ⟨0x3f000000⟩ else admitNonneg32 Binary32.one) = Binary32.one
    decide
  rw [hValEq, one32_val] at hLt
  exact lt_irrefl _ hLt

theorem csluView_refutes_hardcodedLvScale :
    ¬ csluDeliverable.record.Meets (csluView hardcodedLvScaleKernel) := by
  refine csluView_refutes_of_not_valid hardcodedLvScaleKernel ?_
  intro hVal
  have hLt := hVal.slotScaleWitnesses.2.2.2
  have hCfg : (hardcodedLvScaleKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire :=
    mkCsluFactory_init_cfg _ _ csluProbeWire 0
  rw [hCfg] at hLt
  have hEq : hardcodedLvScaleKernel.ops.slotScaleUpdate
      { Acorn.Cslu.Config.forWire csluProbeWire with lv := ⟨0x3dcccccd⟩ }
      Binary32.one ⟨0x3f000000⟩ =
      hardcodedLvScaleKernel.ops.slotScaleUpdate
        (Acorn.Cslu.Config.forWire csluProbeWire) Binary32.one ⟨0x3f000000⟩ := by
    unfold hardcodedLvScaleKernel mkKernel slotScaleUpdate32
    dsimp only
  rw [hEq] at hLt
  exact lt_irrefl _ hLt

theorem csluView_refutes_noRtrl :
    ¬ csluDeliverable.record.Meets (csluView noRtrlKernel) := by
  refine csluView_refutes_of_not_valid noRtrlKernel ?_
  intro hVal
  have hEq := (hVal.rtrlTraceProps Binary32.one .zero .zero).2.2.1 one32_finite
    (by rw [one32_val]; norm_num)
  have hZ : noRtrlKernel.ops.rtrlTrace Binary32.one .zero .zero = .zero := by
    change admit32 .zero = .zero; decide
  rw [hZ, zero32_val, one32_val] at hEq
  norm_num at hEq

theorem csluView_refutes_noGate :
    ¬ csluDeliverable.record.Meets (csluView noGateKernel) := by
  refine csluView_refutes_of_not_valid noGateKernel ?_
  intro hVal
  have hLt := (hVal.unitActGateOpen .zero zero32_finite
    (by rw [zero32_val]; norm_num) (by rw [zero32_val]; norm_num)).2
  change numerical32 Binary32.one < 1 at hLt
  rw [one32_val] at hLt
  exact lt_irrefl _ hLt

theorem csluView_refutes_unboundedBias :
    ¬ csluDeliverable.record.Meets (csluView unboundedBiasKernel) := by
  refine csluView_refutes_of_not_valid unboundedBiasKernel ?_
  intro hVal
  have hCfg : (unboundedBiasKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire :=
    mkCsluFactory_init_cfg _ _ csluProbeWire 0
  have hHi := (hVal.clampParamExact .gateBias ⟨0x41200000⟩).2.2.2.2.1
  rw [hCfg] at hHi
  have h10Fin : (⟨0x41200000⟩ : Binary32).Finite := by decide
  have h10Val : numerical32 (⟨0x41200000⟩ : Binary32) = 10 := by
    change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-20 : Int) = 10; norm_num
  have hEq := hHi h10Fin (by
    change numerical32 defaultBgMax < numerical32 ⟨0x41200000⟩
    rw [defaultBgMax_val, h10Val]; norm_num)
  change admit32 ⟨0x41200000⟩ = defaultBgMax at hEq
  exact absurd hEq (by decide)

theorem csluView_refutes_noDebias :
    ¬ csluDeliverable.record.Meets (csluView noDebiasKernel) := by
  refine csluView_refutes_of_not_valid noDebiasKernel ?_
  intro hVal
  have hEq := (hVal.debiasEmaProps Binary32.one ⟨0x3f000000⟩ .zero).2.2.2
  change admit32 Binary32.one = ⟨0x40000000⟩ at hEq
  exact absurd hEq (by decide)

theorem csluView_refutes_noNullFloor :
    ¬ csluDeliverable.record.Meets (csluView noNullFloorKernel) := by
  refine csluView_refutes_of_not_valid noNullFloorKernel ?_
  intro hVal
  have hEq := (hVal.nullVarFloorProps .zero Binary32.one).2.2 zero32_finite
    (by rw [zero32_val]) one32_finite (by rw [one32_val]; norm_num)
  have hAd0 : admitNonneg32 .zero = .zero := by decide
  change numerical32 (admitNonneg32 .zero) = _ at hEq
  rw [hAd0, zero32_val, one32_val] at hEq
  norm_num at hEq

theorem csluView_refutes_badSlotRewire :
    ¬ csluDeliverable.record.Meets (csluView badSlotRewireKernel) := by
  refine csluView_refutes_of_not_valid badSlotRewireKernel ?_
  intro hVal
  let q : SlotQuery32 :=
    { proposalReady := true
      slotAge := 0
      slotUtil := .zero
      currentChanScore := .zero
      candChanScore := Binary32.one }
  have hCfg : (badSlotRewireKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire :=
    mkCsluFactory_init_cfg _ _ csluProbeWire 0
  have hIff := hVal.slotRewireIff q zero32_finite zero32_finite one32_finite
    (by rw [hCfg]; change (defaultEvictRatio.mul Binary32.one).Finite; decide)
  have hT : badSlotRewireKernel.proposerOps.slotRewireEligible
      (badSlotRewireKernel.factory.init csluProbeWire 0).cfg.proposer q = true := by
    rw [hCfg]
    have hP : (Acorn.Cslu.Config.forWire csluProbeWire).proposer = defaultProposerPolicy := rfl
    rw [hP]
    dsimp only [badSlotRewireKernel, mkKernel, q]
    decide
  have hAge := (hIff.mp hT).2.1
  rw [hCfg] at hAge
  change 512 ≤ 0 at hAge
  exact absurd hAge (by decide)

theorem csluView_refutes_nanPass :
    ¬ csluDeliverable.record.Meets (csluView nanPassKernel) := by
  refine csluView_refutes_of_not_valid nanPassKernel ?_
  intro hVal
  have hAd := hVal.admitWordExact 0x7fc00000
  change (0x7fc00000 : UInt32) =
    if Acorn.R2A2Cap.isFiniteBits32 0x7fc00000 then 0x7fc00000 else 0 at hAd
  exact absurd hAd (by decide)

theorem csluView_refutes_badTieWindow :
    ¬ csluDeliverable.record.Meets (csluView badTieWindowKernel) := by
  refine csluView_refutes_of_not_valid badTieWindowKernel ?_
  intro hVal
  have hCfg : (badTieWindowKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire :=
    mkCsluFactory_init_cfg _ _ csluProbeWire 0
  have hTie := hVal.selectTieIff ⟨0xff7fffff⟩ ⟨0x7f7fffff⟩ (by decide) (by decide)
  have hTrue : badTieWindowKernel.ops.selectTie
      (badTieWindowKernel.factory.init csluProbeWire 0).cfg
      ⟨0xff7fffff⟩ ⟨0x7f7fffff⟩ = true := by
    rw [hCfg]
    change (let diff := admit32 ((admit32 ⟨0x7f7fffff⟩).sub (admit32 ⟨0xff7fffff⟩))
      !diff.less defaultTieWindow.negate && !defaultTieWindow.less diff) = true
    decide
  have hFinDiff := (hTie.mp hTrue).1
  have hNotFin : ¬ ((⟨0x7f7fffff⟩ : Binary32).sub ⟨0xff7fffff⟩).Finite := by decide
  exact hNotFin hFinDiff

theorem csluView_refutes_zeroWork :
    ¬ csluDeliverable.record.Meets (csluView zeroWorkEnvelopeKernel) := by
  refine csluView_refutes_of_not_valid zeroWorkEnvelopeKernel ?_
  intro hVal
  have hW := hVal.workPos csluProbeWire
  change 0 < (0 : UInt64).toNat at hW
  exact Nat.lt_irrefl 0 hW

theorem duplicateSlotIndicesKernel_inIdx_dup :
    (duplicateSlotIndicesKernel.factory.init csluProbeWire 0).mem.wiring.inIdx[0]? = some 0 ∧
      (duplicateSlotIndicesKernel.factory.init csluProbeWire 0).mem.wiring.inIdx[1]? = some 0 := by
  have hInit : duplicateSlotIndicesKernel.factory.init csluProbeWire 0 =
      CsluState.initialWith defaultCsluOps csluProbeWire (dupSlotCfg csluProbeWire) 0 := rfl
  have h0 := CsluState.initialWith_inIdx_get? defaultCsluOps csluProbeWire
    (dupSlotCfg csluProbeWire) 0 0 0 (by decide) (by decide)
  have h1 := CsluState.initialWith_inIdx_get? defaultCsluOps csluProbeWire
    (dupSlotCfg csluProbeWire) 0 0 1 (by decide) (by decide)
  have hIdx0 : 0 * (dupSlotCfg csluProbeWire).sparseFanIn + 0 = 0 := rfl
  have hIdx1 : 0 * (dupSlotCfg csluProbeWire).sparseFanIn + 1 = 1 := rfl
  have hS0 : slotIndexAt (dupSlotCfg csluProbeWire) 0 0 = 0 := by
    unfold slotIndexAt
    have hSlot : (dupSlotCfg csluProbeWire).slotIndices =
        List.replicate 16 (List.replicate 16 0) := rfl
    rw [hSlot]
    rfl
  have hS1 : slotIndexAt (dupSlotCfg csluProbeWire) 0 1 = 0 := by
    unfold slotIndexAt
    have hSlot : (dupSlotCfg csluProbeWire).slotIndices =
        List.replicate 16 (List.replicate 16 0) := rfl
    rw [hSlot]
    rfl
  rw [hIdx0, hS0] at h0
  rw [hIdx1, hS1] at h1
  rw [hInit]
  exact ⟨h0, h1⟩

theorem csluView_refutes_dupSlotIndices :
    ¬ csluDeliverable.record.Meets (csluView duplicateSlotIndicesKernel) := by
  intro h
  have hMem := (cslu_meets.mp h).1.1.2.2.2.2.2.2.2.2.2 (List.replicate 16 0)
  have hCfg : (duplicateSlotIndicesKernel.factory.init csluProbeWire 0).cfg =
      dupSlotCfg csluProbeWire :=
    CsluState.initialWith_cfg defaultCsluOps csluProbeWire _ 0
  simp only [csluView, hCfg, dupSlotCfg] at hMem
  have hNodup := (hMem (by decide)).2.1
  exact absurd hNodup (by decide)

theorem csluView_refutes_unweightedStepScale :
    ¬ csluDeliverable.record.Meets (csluView unweightedStepScaleKernel) := by
  refine csluView_refutes_of_not_valid unweightedStepScaleKernel ?_
  intro hVal
  let cfg := Acorn.Cslu.Config.forWire csluProbeWire
  have hAgF : (⟨0x3d800000⟩ : Binary32).Finite := by decide
  have hAgV : numerical32 (⟨0x3d800000⟩ : Binary32) = 1 / 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
  have hUni := (hVal.slotScaleUniversal cfg Binary32.one ⟨0x3d800000⟩
    (by change defaultLambdaV.Finite; decide)
    (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
    (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
    (by change defaultEpsSlot.Finite; decide)
    (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
    (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
    one32_finite (by rw [one32_val]; norm_num) (by rw [one32_val]; norm_num)
    hAgF (by rw [hAgV]; norm_num) (by rw [hAgV]; norm_num)).2.2
  have hResF : (unweightedStepScaleKernel.ops.slotScaleUpdate cfg Binary32.one
      ⟨0x3d800000⟩).Finite :=
    (hVal.slotScaleZeroCFloor cfg Binary32.one ⟨0x3d800000⟩).1
  have hCapF : (⟨0x3f7f0000⟩ : Binary32).Finite := by decide
  have hCapV : numerical32 (⟨0x3f7f0000⟩ : Binary32) = 255 / 256 := by
    change (1 : ℚ) * 16711680 * (2 : ℚ) ^ (-24 : Int) = 255 / 256; norm_num
  have hLt : (unweightedStepScaleKernel.ops.slotScaleUpdate cfg Binary32.one ⟨0x3d800000⟩).less
      ⟨0x3f7f0000⟩ = true := by
    have hLv : cfg.lv = defaultLambdaV := rfl
    change (let v := admitNonneg32 Binary32.one
      let a := admitNonneg32 ⟨0x3d800000⟩
      (if a == .zero then v
      else
        let v64 := Conversion.widen v
        let a64 := Conversion.widen a
        let lv64 := Conversion.widen (admitNonneg32 cfg.lv)
        let om := PortableTrig.one64.sub lv64
        let vDec := (om.mul v64).add (lv64.mul a64)
        let vNew := if vDec.less a64 then a64 else vDec
        admitNonneg32 (Conversion.narrow vNew)).less ⟨0x3f7f0000⟩) = true
    rw [hLv]
    decide
  rw [numerical32_less _ _ hResF hCapF, hCapV, decide_eq_true_eq] at hLt
  have hResLtR : (numerical32 (unweightedStepScaleKernel.ops.slotScaleUpdate cfg Binary32.one
      ⟨0x3d800000⟩) : ℝ) < 255 / 256 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hLt
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hTargetGt : (998 / 1000 : ℝ) < max (numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ)
      ((1 - 2 * (numerical32 cfg.lv : ℝ) * (numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ) /
        ((numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ) + (numerical32 Binary32.one : ℝ) +
          (numerical32 cfg.epsSlot : ℝ))) * (numerical32 Binary32.one : ℝ) +
        (2 * (numerical32 cfg.lv : ℝ) * (numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ) /
          ((numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ) + (numerical32 Binary32.one : ℝ) +
            (numerical32 cfg.epsSlot : ℝ))) *
          (numerical32 (⟨0x3d800000⟩ : Binary32) : ℝ)) := by
    have hLvEq : cfg.lv = defaultLambdaV := rfl
    have hEpsEq : cfg.epsSlot = defaultEpsSlot := rfl
    rw [hLvEq, hEpsEq, defaultLambdaV_val, defaultEpsSlot_val, one32_val, hAgV]
    norm_num
  have hAbs := abs_le.mp hUni
  linarith only [hAbs.1, hResLtR, hTargetGt]

theorem csluView_refutes_signOnlyNormStep :
    ¬ csluDeliverable.record.Meets (csluView signOnlyNormStepKernel) := by
  refine csluView_refutes_of_not_valid signOnlyNormStepKernel ?_
  intro hVal
  have hHalfF : (⟨0x3f000000⟩ : Binary32).Finite := by decide
  have hHalfV : numerical32 (⟨0x3f000000⟩ : Binary32) = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hCfg : (signOnlyNormStepKernel.factory.init csluProbeWire 0).cfg =
      Acorn.Cslu.Config.forWire csluProbeWire :=
    mkCsluFactory_init_cfg _ _ csluProbeWire 0
  have hUni := ((hVal.slotNormProps ⟨0x3f000000⟩ Binary32.one).2.2.2.2.2.2
    hHalfF (by rw [hHalfV]; norm_num)
    one32_finite (by rw [one32_val]; norm_num) (by rw [one32_val]; norm_num)).2.2
  rw [hCfg] at hUni
  have hOut : signOnlyNormStepKernel.ops.slotNormStep (Acorn.Cslu.Config.forWire csluProbeWire)
      ⟨0x3f000000⟩ Binary32.one = defaultAlphaRec := by
    change (let g := admit32 ⟨0x3f000000⟩
      if g == .zero then .zero
      else if g.less .zero then (admitNonneg32 defaultAlphaRec).negate
      else admitNonneg32 defaultAlphaRec) = defaultAlphaRec
    decide
  rw [hOut] at hUni
  have hAr : (Acorn.Cslu.Config.forWire csluProbeWire).alphaRec = defaultAlphaRec := rfl
  have hEps : (Acorn.Cslu.Config.forWire csluProbeWire).epsSlot = defaultEpsSlot := rfl
  rw [hAr, hEps, defaultAlphaRec_val, defaultEpsSlot_val, hHalfV, one32_val] at hUni
  norm_num at hUni

end AcornVerif.Intent.CsluImplementation
