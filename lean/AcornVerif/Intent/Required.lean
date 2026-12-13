module

public import AcornVerif.Intent.BeforeFixes
public import AcornVerif.Intent.BigClassBlindCompare
public import AcornVerif.Intent.CsluBlindCompare
public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.Frame2BlindCompare
public import AcornVerif.Intent.Implementations
public import AcornVerif.Intent.OneStreamBlindCompare24
public import AcornVerif.Intent.R2A2CapBlindCompare
public import AcornVerif.Intent.StreamPostconditionBlindCompare
public import AcornVerif.Intent.WorldInterfaceBlindCompare24

@[expose] public section

namespace AcornVerif.Intent.Required

open LeanIntent
open AcornVerif.Intent.DayCycle
open AcornVerif.Intent.Decisions
open AcornVerif.Intent.Hash
open AcornVerif.Intent.WorldInterface
open AcornVerif.Intent.OneStream

theorem day_o2 : O2 dayCycle :=
  dayCycle_o2 (lo := 0) (hi := 1) (by decide) quarterSight

theorem day_o2Run : O2Run dayCycle :=
  dayCycle_o2Run (lo := 0) (hi := 1) (by decide) quarterSight_injective

theorem day_o3 : O3 dayCycle :=
  dayCycle_o3 () .wait (lo := 0) (hi := 1) (Nat.lt_irrefl 0) quarterSight

theorem day_o4 : O4 dayCycle :=
  dayCycle_o4 () .wait 0 0 Nat.lt_irrefl

theorem day_o5 : O5 dayCycle .widest :=
  dayCycle_o5_widest

theorem day_not_o5_eq : ¬ O5 dayCycle .eq :=
  dayCycle_not_o5_eq (lo := 0) (hi := 1) (by decide) quarterSight_injective

theorem day_everyDayAlike :
    (everyDayAlike (Ctx := Unit) (Act := Acorn.Host.Action) (Obs := UInt8) (E := Nat)).HoldsOf
      dayCycle :=
  everyDayAlike_holds

theorem day_seesQuarter :
    (seesQuarterOfDay (Ctx := Unit) (Act := Acorn.Host.Action) (Obs := UInt8) (E := Nat)).HoldsOf
      dayCycle :=
  seesQuarterOfDay_holds

theorem day_refutes_dayOrNightOnly :
    ¬ dayCycle.Meets (dayOrNightOnly (lo := 0) (hi := 1) (0 : UInt8) (4 : UInt8)) :=
  dayCycle_refutes_dayOrNightOnly () (lo := 0) (hi := 1) 0 4

theorem day_nightCostVaries :
    (nightCostVaries (Ctx := Unit) (Act := Acorn.Host.Action) (Obs := UInt8) (E := Nat)).HoldsOf
      dayCycle :=
  nightCostVaries_holds () .wait (lo := 0) (hi := 1) (hi' := 2) (by decide) (by decide)
    (by decide) quarterSight_injective

def dayRequired : LeanIntent.Required dayDeliverable where
  o2 := day_o2
  o2Run := .proved day_o2Run
  o3 := day_o3
  o4 := day_o4
  freedom := .widest
  o5 := day_o5
  comparison := .cases
    [⟨day_everyDayAlike⟩, ⟨day_seesQuarter⟩, ⟨day_refutes_dayOrNightOnly⟩, ⟨day_nightCostVaries⟩]
    "pilot blind formalization (docs/spec-first-pilot.md) predates committed blind records; \
      divergence consequences proved on dayCycle"
  additional := [⟨day_not_o5_eq⟩, ⟨dayCycle_not_o4_without_a_situation⟩,
    ⟨Implementations.dayView_refutes_const⟩, ⟨Implementations.dayView_no_const_impl⟩,
    ⟨Implementations.dayView_nonConstant⟩, ⟨@payAndAct_spends⟩, ⟨@observe_day⟩]

def hashRequired : LeanIntent.Required hashDeliverable where
  o2 := hashes_o2
  o2Run := .proved hashes_o2Run
  o3 := hashes_o3
  o4 := hashes_o4
  freedom := .widest
  o5 := hashes_o5_widest
  comparison := .cases
    [⟨oneChangeMoves_holds⟩, ⟨noFixedRule_holds⟩, ⟨rulesOutPlainCombinations_holds⟩, ⟨replay_holds⟩]
    "pilot blind formalization (docs/spec-first-pilot.md) predates committed blind records; \
      divergence consequences proved on hashes"
  additional := [⟨BeforeFixes.hashes_refuses_before⟩]

theorem worldInterface_separates_blind :
    worldInterface.Meets WorldInterface.Compare.deferredStop ∧
      ¬ WorldInterface.BlindReading24.worldInterface24Blind.Meets
        WorldInterface.Compare.deferredStop :=
  WorldInterface.Compare24.deferredStop_separates

def worldInterfaceRequired : LeanIntent.Required worldInterfaceDeliverable where
  o2 := worldInterface_o2
  o2Run := .proved worldInterface_o2Run
  o3 := worldInterface_o3
  o4 := worldInterface_o4
  freedom := .widest
  o5 := worldInterface_o5_widest
  comparison := .records WorldInterface.BlindReading24.worldInterface24Blind
    (.separates WorldInterface.Compare.deferredStop worldInterface_separates_blind)
    (.implies WorldInterface.Compare24.theirs_implies_mine)
  additional := [⟨worldInterface_not_o5_eq⟩, ⟨worldInterface_pairs⟩,
    ⟨allowsChangingActions_holds⟩, ⟨rulesOutNoAvailableActions_holds⟩]

theorem oneStream_separates_blind :
    oneStream.Meets OneStream.Cases.case6 ∧
      ¬ OneStream.BlindReading24.oneStream24Blind.Meets OneStream.Cases.case6 :=
  OneStream.Compare24.case6_separates

theorem blind_separates_oneStream :
    OneStream.BlindReading24.oneStream24Blind.Meets OneStream.plansMore ∧
      ¬ oneStream.Meets OneStream.plansMore :=
  OneStream.Compare24.plansMore_separates

def oneStreamRequired : LeanIntent.Required oneStreamDeliverable where
  o2 := oneStream_o2
  o2Run := .proved oneStream_o2Run
  o3 := oneStream_o3
  o4 := oneStream_o4
  freedom := .widest
  o5 := oneStream_o5_widest
  comparison := .records OneStream.BlindReading24.oneStream24Blind
    (.separates OneStream.Cases.case6 oneStream_separates_blind)
    (.separates OneStream.plansMore blind_separates_oneStream)
  additional := [⟨oneStream_not_o5_eq⟩, ⟨oneStream_pairs⟩,
    ⟨rulesOutDoubleLearning_holds⟩, ⟨severalInternalUpdates_holds⟩]

theorem frame2_o2_ready : O2 Frame2.frame2 :=
  Frame2.frame2_o2

theorem frame2_o2Run_ready : O2Run Frame2.frame2 :=
  Frame2.frame2_o2Run

theorem frame2_o3_ready : O3 Frame2.frame2 :=
  Frame2.frame2_o3

theorem frame2_o4_ready : O4 Frame2.frame2 :=
  Frame2.frame2_o4

theorem frame2_o5_ready : O5 Frame2.frame2 .widest :=
  Frame2.frame2_o5_widest

theorem frame2_not_o5_eq_ready : ¬ O5 Frame2.frame2 .eq :=
  Frame2.frame2_not_o5_eq

theorem frame2_separates_blind :
    Frame2.frame2.Meets Frame2.Compare.regretMinEqCutoff ∧
      ¬ Frame2.BlindReading.frame2Blind.Meets Frame2.Compare.regretMinEqCutoff :=
  ⟨Frame2.Compare.regretMinEqCutoff_mine, Frame2.Compare.regretMinEqCutoff_not_theirs⟩

theorem blind_separates_frame2 :
    Frame2.BlindReading.frame2Blind.Meets Frame2.Compare.case16ZeroMemBound ∧
      ¬ Frame2.frame2.Meets Frame2.Compare.case16ZeroMemBound :=
  ⟨Frame2.Compare.case16ZeroMemBound_theirs, Frame2.Compare.case16ZeroMemBound_not_mine⟩

noncomputable def frame2Required : LeanIntent.Required frame2Deliverable where
  o2 := frame2_o2_ready
  o2Run := .proved frame2_o2Run_ready
  o3 := frame2_o3_ready
  o4 := frame2_o4_ready
  freedom := .widest
  o5 := frame2_o5_ready
  comparison := .records Frame2.BlindReading.frame2Blind
    (.separates Frame2.Compare.regretMinEqCutoff frame2_separates_blind)
    (.separates Frame2.Compare.case16ZeroMemBound blind_separates_frame2)
  additional := [⟨frame2_not_o5_eq_ready⟩, ⟨Frame2.frame2_pairs⟩,
    ⟨Frame2.selectedOnlyRouterEval_clocked_fail⟩, ⟨Frame2.rulesOutSelectedOnlyRouter_holds⟩]

theorem bigClass10_separates_blind :
    BigClass.bigClass10.Meets (BigClass.twoSitTenDoors List.sum 1) ∧
      ¬ BigClass.BlindReading.bigClass10Blind.Meets (BigClass.twoSitTenDoors List.sum 1) :=
  BigClass.Compare.twoSitTenDoors_separates

theorem blind_separates_bigClass10 :
    BigClass.BlindReading.bigClass10Blind.Meets BigClass.Compare.duplicatedTenDoors ∧
      ¬ BigClass.bigClass10.Meets BigClass.Compare.duplicatedTenDoors :=
  BigClass.Compare.duplicatedTenDoors_separates

def bigClass10Required : LeanIntent.Required bigClass10Deliverable where
  o2 := BigClass.bigClass10_o2
  o2Run := .proved BigClass.bigClass10_o2Run
  o3 := BigClass.bigClass10_o3
  o4 := BigClass.bigClass10_o4
  freedom := .widest
  o5 := BigClass.bigClass10_o5_widest
  comparison := .records BigClass.BlindReading.bigClass10Blind
    (.separates (BigClass.twoSitTenDoors List.sum 1) bigClass10_separates_blind)
    (.separates BigClass.Compare.duplicatedTenDoors blind_separates_bigClass10)
  additional := [⟨BigClass.bigClass10_not_o5_eq⟩, ⟨BigClass.bigClass10_pairs⟩,
    ⟨BigClass.noFrozenSolvesMoreThanTenth_holds⟩, ⟨BigClass.firstAttemptAtMostTenth_holds⟩,
    ⟨BigClass.rulesOutTwoDoors_holds10⟩, ⟨BigClass.countedNoDuplicates_holds10⟩,
    ⟨BigClass.countedDistinctSemantics_holds10⟩,
    ⟨BigClass.rulesOutDuplicateTenDoors_holds10⟩,
    ⟨BigClass.rulesOutAliasedTenDoors_holds10⟩,
    ⟨BigClass.rulesOutDelayedRevealing_holds10⟩,
    ⟨BigClass.allowsMultiSituation_holds10⟩,
    ⟨BigClass.Compare.aliasedTwentyDoors_separates⟩,
    ⟨BigClass.Compare.meets_iff_of_single_and_distinct⟩]

theorem streamPostcondition_separates_blind :
    StreamPostcondition.streamPostcondition.Meets
        StreamPostcondition.Compare.postHorizonUnpaidGoalTrial ∧
      ¬ StreamPostcondition.BlindReading.streamPostconditionBlind.Meets
        StreamPostcondition.Compare.postHorizonUnpaidGoalTrial :=
  StreamPostcondition.Compare.postHorizonUnpaidGoalTrial_separates

theorem blind_separates_streamPostcondition :
    StreamPostcondition.BlindReading.streamPostconditionBlind.Meets
        StreamPostcondition.Compare.shapingRewardTrial ∧
      ¬ StreamPostcondition.streamPostcondition.Meets
        StreamPostcondition.Compare.shapingRewardTrial :=
  StreamPostcondition.Compare.shapingRewardTrial_separates

def streamPostconditionRequired : LeanIntent.Required streamPostconditionDeliverable where
  o2 := StreamPostcondition.streamPostcondition_o2
  o2Run := .proved StreamPostcondition.streamPostcondition_o2Run
  o3 := StreamPostcondition.streamPostcondition_o3
  o4 := StreamPostcondition.streamPostcondition_o4
  freedom := .widest
  o5 := StreamPostcondition.streamPostcondition_o5_widest
  comparison := .records StreamPostcondition.BlindReading.streamPostconditionBlind
    (.separates StreamPostcondition.Compare.postHorizonUnpaidGoalTrial
      streamPostcondition_separates_blind)
    (.separates StreamPostcondition.Compare.shapingRewardTrial blind_separates_streamPostcondition)
  additional := [⟨StreamPostcondition.streamPostcondition_not_o5_eq⟩,
    ⟨StreamPostcondition.streamPostcondition_pairs⟩,
    ⟨StreamPostcondition.streamRulesOutUnpaidGoal_holds⟩,
    ⟨StreamPostcondition.streamRulesOutShapingReward_holds⟩,
    ⟨StreamPostcondition.streamNegativeNonGoalAllowed_holds⟩,
    ⟨StreamPostcondition.Compare.unpaidGoalTrial_fails_both⟩,
    ⟨StreamPostcondition.Compare.unvisitedGoalTrial_fails_both⟩,
    ⟨StreamPostcondition.streamRulesOutZeroCutoff_holds⟩,
    ⟨StreamPostcondition.streamRulesOutSingletonBound_holds⟩,
    ⟨StreamPostcondition.streamRulesOutRivalHostile_holds⟩,
    ⟨StreamPostcondition.streamForgettingRelearnAtZeroLapses_holds⟩,
    ⟨StreamPostcondition.streamRulesOutDriftForgetful_holds⟩]

def r2a2CapRequired : LeanIntent.Required r2a2CapDeliverable where
  o2 := R2A2Cap.r2a2Cap_o2
  o2Run := .proved R2A2Cap.r2a2Cap_o2Run
  o3 := R2A2Cap.r2a2Cap_o3
  o4 := R2A2Cap.r2a2Cap_o4
  freedom := .rel R2A2Cap.R2A2CapFreedom
  o5 := R2A2Cap.r2a2Cap_o5_rel
  comparison := .records R2A2Cap.r2a2CapBlind
    (.implies R2A2Cap.Compare.r2a2Cap_implies_blind)
    (.separates R2A2Cap.Compare.constFiniteAdmitModel
      R2A2Cap.Compare.constFiniteAdmitModel_separates)
  additional := [⟨R2A2Cap.r2a2Cap_o1⟩, ⟨R2A2Cap.r2a2Cap_o5_widest⟩, ⟨R2A2Cap.r2a2Cap_not_o5_eq⟩,
    ⟨R2A2Cap.r2a2Cap_pairs⟩, ⟨R2A2Cap.blockBetaPair_oPair⟩,
    ⟨R2A2Cap.stepSizeWithinBudget_holds⟩, ⟨R2A2Cap.saturatedZeroUtility_holds⟩,
    ⟨R2A2Cap.tieBoundarySensitive_holds⟩, ⟨R2A2Cap.rulesOutFailureModes_holds⟩,
    ⟨R2A2Cap.requiresSparseGdAndSkip_holds⟩, ⟨R2A2Cap.tieWindowFreedom_holds⟩,
    ⟨R2A2Cap.paramScaleFreedom_holds⟩, ⟨R2A2Cap.Compare.meets_iff_blind_and_step3_catches⟩,
    ⟨R2A2Cap.Compare.wraparoundBetaModel_separates⟩,
    ⟨R2A2Cap.Compare.wraparoundBiasModel_separates⟩,
    ⟨R2A2Cap.Compare.not_blind_implies_r2a2Cap⟩,
    ⟨R2A2Cap.Compare.baseModel_meets_both⟩,
    ⟨R2A2Cap.Compare.failureModes_fail_both⟩,
    ⟨Implementations.r2a2CapView_refutes_lobotomizedStub⟩,
    ⟨Implementations.r2a2CapView_no_lobotomizedStub_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_lobotomizedStub⟩,
    ⟨Implementations.r2a2CapView_refutes_noOpFactory⟩,
    ⟨Implementations.r2a2CapView_no_noOpFactory_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_noOpFactory⟩,
    ⟨Implementations.r2a2CapView_refutes_mismatchedFactory⟩,
    ⟨Implementations.r2a2CapView_no_mismatchedFactory_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_mismatchedFactory⟩,
    ⟨Implementations.r2a2CapView_refutes_constStepSize⟩,
    ⟨Implementations.r2a2CapView_no_constStepSize_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_constStepSize⟩,
    ⟨Implementations.r2a2CapView_refutes_nanPass⟩,
    ⟨Implementations.r2a2CapView_no_nanPass_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_nanPass⟩,
    ⟨Implementations.r2a2CapView_refutes_uncappedBeta⟩,
    ⟨Implementations.r2a2CapView_no_uncappedBeta_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_uncappedBeta⟩,
    ⟨Implementations.r2a2CapView_refutes_frozenBeta⟩,
    ⟨Implementations.r2a2CapView_no_frozenBeta_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_frozenBeta⟩,
    ⟨Implementations.r2a2CapView_refutes_meanUtil⟩,
    ⟨Implementations.r2a2CapView_no_meanUtil_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_meanUtil⟩,
    ⟨Implementations.r2a2CapView_refutes_thresholdGt⟩,
    ⟨Implementations.r2a2CapView_no_thresholdGt_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_thresholdGt⟩,
    ⟨Implementations.r2a2CapView_refutes_frozenGt⟩,
    ⟨Implementations.r2a2CapView_no_frozenGt_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_frozenGt⟩,
    ⟨Implementations.r2a2CapView_refutes_badBiasTransfer⟩,
    ⟨Implementations.r2a2CapView_no_badBiasTransfer_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_badBiasTransfer⟩,
    ⟨Implementations.r2a2CapView_refutes_badTieWindow⟩,
    ⟨Implementations.r2a2CapView_no_badTieWindow_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_badTieWindow⟩,
    ⟨Implementations.r2a2CapView_refutes_zeroWork⟩,
    ⟨Implementations.r2a2CapView_no_zeroWork_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_zeroWork⟩,
    ⟨Implementations.r2a2CapView_refutes_dupFanIn⟩,
    ⟨Implementations.r2a2CapView_no_dupFanIn_impl⟩,
    ⟨Implementations.r2a2CapView_nonConstant_dupFanIn⟩,
    ⟨R2A2CapImplementation.admitWord32_exact_linkage⟩,
    ⟨R2A2CapImplementation.admitWord32_binary32_exact⟩,
    ⟨R2A2CapImplementation.buildFanInIndices_valid⟩,
    ⟨R2A2CapImplementation.forWire_betaMax_eq_ln_eta⟩,
    ⟨R2A2CapImplementation.stepSize32_exp_error⟩,
    ⟨R2A2CapImplementation.updateBeta32_and_stepSize32_bounds⟩,
    ⟨R2A2CapImplementation.stepSize32_strictMono_witness⟩,
    ⟨R2A2CapImplementation.updateBeta32_exact⟩,
    ⟨R2A2CapImplementation.sparseUnit32_bounds⟩,
    ⟨R2A2CapImplementation.sparseUnit32_approx⟩,
    ⟨R2A2CapImplementation.sparseUnit32_responsive⟩,
    ⟨R2A2CapImplementation.perturbationUtil32_props⟩,
    ⟨R2A2CapImplementation.perturbationUtil32_mono⟩,
    ⟨R2A2CapImplementation.gtEligible32_iff⟩,
    ⟨R2A2CapImplementation.biasTransfer32_bounds⟩,
    ⟨R2A2CapImplementation.selectTie32_iff⟩,
    ⟨R2A2CapImplementation.selectTie32_nonfinite_false⟩,
    ⟨R2A2CapImplementation.selectTie32_overflow_false⟩,
    ⟨R2A2CapImplementation.r2a2CapWireFactory_session_handshake_and_step⟩,
    ⟨R2A2CapImplementation.r2a2CapWireFactory_twoStep_wBias_changes⟩,
    ⟨R2A2CapImplementation.abs32_finite_and_val⟩,
    ⟨R2A2CapImplementation.maxEmaUpdate_props⟩,
    ⟨R2A2CapImplementation.maxEmaNorm_props⟩,
    ⟨R2A2CapImplementation.applyRewNorm_props⟩,
    ⟨R2A2CapImplementation.applyRewNorm_unit_from_zero⟩,
    ⟨R2A2CapImplementation.computeDb_props⟩,
    ⟨R2A2CapImplementation.computeDb_default_ito_bounded⟩,
    ⟨R2A2CapImplementation.sparseUnitSteps_props⟩,
    ⟨R2A2CapImplementation.updateBlockBetas_h1f_inactive_preserved⟩,
    ⟨R2A2CapImplementation.replaceGtSparse_zeros_vSp⟩,
    ⟨R2A2CapImplementation.replaceGtHead_zeros_vNl⟩,
    ⟨R2A2CapImplementation.applyGtReplacement_zeros_selfScale⟩,
    ⟨R2A2CapImplementation.r2a2CapKernel_valid⟩,
    ⟨R2A2CapImplementation.r2a2CapView_refutes_of_not_valid⟩]

def csluRequired : LeanIntent.Required csluDeliverable where
  o2 := Cslu.cslu_o2
  o2Run := .proved Cslu.cslu_o2Run
  o3 := Cslu.cslu_o3
  o4 := Cslu.cslu_o4
  freedom := .rel Cslu.CsluFreedom
  o5 := Cslu.cslu_o5_rel
  comparison := .records Cslu.csluBlind
    (.implies Cslu.Compare.cslu_implies_blind)
    (.implies Cslu.Compare.blind_implies_cslu)
  additional := [⟨Cslu.cslu_o1⟩, ⟨Cslu.cslu_o5_widest⟩, ⟨Cslu.cslu_not_o5_eq⟩,
    ⟨Cslu.cslu_pairs⟩, ⟨Cslu.csluLatchPair_oPair⟩, ⟨Cslu.checkpointPair_oPair⟩,
    ⟨@Cslu.proposerDecay_swap_meets⟩, ⟨Cslu.fastDecayModel_meets⟩,
    ⟨Cslu.csluLatchAndOverride_holds⟩, ⟨Cslu.zeroCFloorIdleFreeze_holds⟩,
    ⟨Cslu.overshootAndL2Bounded_holds⟩, ⟨Cslu.tieBoundarySensitive_holds⟩,
    ⟨Cslu.rulesOutFailureModes_holds⟩, ⟨Cslu.proposerDecaySeamFreedom_holds⟩,
    ⟨Cslu.tieWindowFreedom_holds⟩, ⟨Cslu.scaleWorkFreedom_holds⟩,
    ⟨Cslu.Compare.cslu_iff_blind⟩, ⟨Cslu.Compare.preStep3_and_prefixFree_iff_cslu⟩,
    ⟨Cslu.Compare.nonPrefixFreeCodecModel_passes_preStep3⟩,
    ⟨Cslu.Compare.nonPrefixFreeCodecModel_separates_preStep3⟩,
    ⟨Cslu.Compare.baseModel_meets_both⟩, ⟨Cslu.Compare.fastDecayModel_meets_both⟩,
    ⟨Cslu.Compare.failureModes_fail_both⟩,
    ⟨Implementations.csluView_refutes_lobotomizedStub⟩,
    ⟨Implementations.csluView_no_lobotomizedStub_impl⟩,
    ⟨Implementations.csluView_nonConstant_lobotomizedStub⟩,
    ⟨Implementations.csluView_refutes_noOpFactory⟩,
    ⟨Implementations.csluView_no_noOpFactory_impl⟩,
    ⟨Implementations.csluView_nonConstant_noOpFactory⟩,
    ⟨Implementations.csluView_refutes_mismatchedFactory⟩,
    ⟨Implementations.csluView_no_mismatchedFactory_impl⟩,
    ⟨Implementations.csluView_nonConstant_mismatchedFactory⟩,
    ⟨Implementations.csluView_refutes_cFloorLeak⟩,
    ⟨Implementations.csluView_no_cFloorLeak_impl⟩,
    ⟨Implementations.csluView_nonConstant_cFloorLeak⟩,
    ⟨Implementations.csluView_refutes_instantDropScale⟩,
    ⟨Implementations.csluView_no_instantDropScale_impl⟩,
    ⟨Implementations.csluView_nonConstant_instantDropScale⟩,
    ⟨Implementations.csluView_refutes_frozenScale⟩,
    ⟨Implementations.csluView_no_frozenScale_impl⟩,
    ⟨Implementations.csluView_nonConstant_frozenScale⟩,
    ⟨Implementations.csluView_refutes_hardcodedLvScale⟩,
    ⟨Implementations.csluView_no_hardcodedLvScale_impl⟩,
    ⟨Implementations.csluView_nonConstant_hardcodedLvScale⟩,
    ⟨Implementations.csluView_refutes_noRtrl⟩,
    ⟨Implementations.csluView_no_noRtrl_impl⟩,
    ⟨Implementations.csluView_nonConstant_noRtrl⟩,
    ⟨Implementations.csluView_refutes_noGate⟩,
    ⟨Implementations.csluView_no_noGate_impl⟩,
    ⟨Implementations.csluView_nonConstant_noGate⟩,
    ⟨Implementations.csluView_refutes_unboundedBias⟩,
    ⟨Implementations.csluView_no_unboundedBias_impl⟩,
    ⟨Implementations.csluView_nonConstant_unboundedBias⟩,
    ⟨Implementations.csluView_refutes_noDebias⟩,
    ⟨Implementations.csluView_no_noDebias_impl⟩,
    ⟨Implementations.csluView_nonConstant_noDebias⟩,
    ⟨Implementations.csluView_refutes_noNullFloor⟩,
    ⟨Implementations.csluView_no_noNullFloor_impl⟩,
    ⟨Implementations.csluView_nonConstant_noNullFloor⟩,
    ⟨Implementations.csluView_refutes_badSlotRewire⟩,
    ⟨Implementations.csluView_no_badSlotRewire_impl⟩,
    ⟨Implementations.csluView_nonConstant_badSlotRewire⟩,
    ⟨Implementations.csluView_refutes_nanPass⟩,
    ⟨Implementations.csluView_no_nanPass_impl⟩,
    ⟨Implementations.csluView_nonConstant_nanPass⟩,
    ⟨Implementations.csluView_refutes_badTieWindow⟩,
    ⟨Implementations.csluView_no_badTieWindow_impl⟩,
    ⟨Implementations.csluView_nonConstant_badTieWindow⟩,
    ⟨Implementations.csluView_refutes_zeroWork⟩,
    ⟨Implementations.csluView_no_zeroWork_impl⟩,
    ⟨Implementations.csluView_nonConstant_zeroWork⟩,
    ⟨Implementations.csluView_refutes_dupSlotIndices⟩,
    ⟨Implementations.csluView_no_dupSlotIndices_impl⟩,
    ⟨Implementations.csluView_nonConstant_dupSlotIndices⟩,
    ⟨Implementations.csluView_refutes_unweightedStepScale⟩,
    ⟨Implementations.csluView_no_unweightedStepScale_impl⟩,
    ⟨Implementations.csluView_nonConstant_unweightedStepScale⟩,
    ⟨Implementations.csluView_refutes_signOnlyNormStep⟩,
    ⟨Implementations.csluView_no_signOnlyNormStep_impl⟩,
    ⟨Implementations.csluView_nonConstant_signOnlyNormStep⟩,
    ⟨CsluImplementation.admitWord32_exact_linkage⟩,
    ⟨CsluImplementation.buildSlotIndices_valid⟩,
    ⟨CsluImplementation.forWire_slotIndices_coupled⟩,
    ⟨CsluImplementation.duplicateSlotIndicesKernel_inIdx_dup⟩,
    ⟨CsluImplementation.unitAct32_props⟩,
    ⟨CsluImplementation.unitAct32_gate_open_on_bias_range⟩,
    ⟨CsluImplementation.unitAct32_strictMono_witness⟩,
    ⟨CsluImplementation.csluStep32_props⟩,
    ⟨CsluImplementation.rtrlTrace32_props⟩,
    ⟨CsluImplementation.slotScaleUpdate32_props⟩,
    ⟨CsluImplementation.slotScaleUpdate32_universal⟩,
    ⟨CsluImplementation.slotScaleUpdate32_peak_ge⟩,
    ⟨CsluImplementation.slotScaleUpdate32_witnesses⟩,
    ⟨CsluImplementation.slotNormStep32_props⟩,
    ⟨CsluImplementation.slotNormStep32_universal⟩,
    ⟨CsluImplementation.clampParam32_exact⟩,
    ⟨CsluImplementation.capScale32_props⟩,
    ⟨CsluImplementation.debiasEma32_props⟩,
    ⟨CsluImplementation.nullVarFloor32_props⟩,
    ⟨CsluImplementation.eventWeight32_props⟩,
    ⟨CsluImplementation.eventWeight32_approx_and_mono⟩,
    ⟨CsluImplementation.slotRewireEligible32_iff⟩,
    ⟨CsluImplementation.selectTieCslu32_iff⟩,
    ⟨CsluImplementation.selectTieCslu32_nonfinite_false⟩,
    ⟨CsluImplementation.csluWireFactory_twoStep_wBias_changes⟩,
    ⟨CsluImplementation.csluKernel_valid⟩,
    ⟨CsluImplementation.csluView_refutes_of_not_valid⟩]

end AcornVerif.Intent.Required
