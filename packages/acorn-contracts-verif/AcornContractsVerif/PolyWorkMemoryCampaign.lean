module

public import AcornContractsVerif.PolyWorkMemoryLoophole

@[expose] public section

namespace AcornVerif.PolyWorkMemoryCampaign

open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork AcornVerif.PolyWorkMemory
open AcornVerif.PolyWorkMemoryThreeAxis AcornVerif.PolyWorkMemoryClock
open AcornVerif.PolyWorkMemoryWitnesses AcornVerif.WindowFreezing
open AcornVerif.PolyWorkMemoryScores AcornVerif.PolyWorkMemoryLoophole

structure StoredThreeAxisBigCampaign (fixed : Features.Interface) (obsCount : Nat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (budget looseBudget : StoredResourceBudget)
    (denom length slots margin cutoff horizon windowWidth : Nat) where
  family : WorldClass fixed
  goals : family.Goals
  cover : Nat
  pay : Features.Percept fixed → ℚ
  assignments : List (Fin (slots + 1) → family.Index)
  assignmentsDistinct : assignments.Nodup
  cutoffPos : 0 < cutoff
  postCutoffCausalRoom : cutoff + 2 < horizon
  twoCycles : 2 * (slots + 1) * (length + 1) ≤ horizon
  horizonFitsBits : horizon ≤ 2 ^ budget.mutableMemoryBits
  windowPos : 1 ≤ windowWidth
  concealed : SmallShareConcealedClass family goals length cover denom
  beyond : FeasibleBeyondCapacity family goals length slots budget.mutableMemoryBits margin
  beyondCoverEq : beyond.cover = cover
  beyondMembersEq : beyond.members = concealed.members
  assignmentsInMembers : ∀ assignment ∈ assignments, ∀ slot, assignment slot ∈ concealed.members
  assignmentsComplete : ∀ assignment : Fin (slots + 1) → family.Index,
    (∀ slot, assignment slot ∈ concealed.members) → assignment ∈ assignments
  payLow : ℚ
  payHigh : ℚ
  payGap : payLow < payHigh
  payAligned : ∀ index ∈ concealed.members, ∀ state,
    Reachable (family.world index) (family.start index) state →
      ((goals index).satisfied state → pay ((family.world index).percept state) = payHigh) ∧
      (¬ (goals index).satisfied state → pay ((family.world index).percept state) = payLow)
  budgetOrder : budget.le looseBudget
  looseBeatsAllMemory : ∃ loose : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount,
    StoredCodeWithin read looseBudget loose ∧
    ∀ bounded : Kernel.Agent fixed, MemoryWithin bounded budget.mutableMemoryBits →
      classStreamSum (campaignClass family length slots) assignments pay bounded 0 horizon <
        classStreamSum (campaignClass family length slots) assignments pay
          (loose.toCostedPolyAgent read).toKernel.agent 0 horizon
  learnerBeatsAllMemoryWindow :
    ∃ learner : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount,
      StoredCodeWithin read budget learner ∧
      (∀ rival : Kernel.Agent fixed, MemoryWithin rival budget.mutableMemoryBits →
        FreezesWithRecentWindowOnClass (campaignClass family length slots) rival cutoff
            windowWidth →
          classStreamSum (campaignClass family length slots) assignments pay rival cutoff horizon <
            classStreamSum (campaignClass family length slots) assignments pay
              (learner.toCostedPolyAgent read).toKernel.agent cutoff horizon) ∧
      (∀ (win : PerceptWindow fixed) (rival : Kernel.Agent fixed),
        MemoryWithin rival budget.mutableMemoryBits →
        FreezesWithWindowOnClass win (campaignClass family length slots) rival cutoff →
          classStreamSum (campaignClass family length slots) assignments pay rival cutoff horizon <
            classStreamSum (campaignClass family length slots) assignments pay
              (learner.toCostedPolyAgent read).toKernel.agent cutoff horizon)
  frozenBeatsExperienceFree :
    ∃ frozen : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount,
      StoredCodeWithin read budget frozen ∧
      FreezesOnClass (campaignClass family length slots)
        (frozen.toCostedPolyAgent read).toKernel.agent cutoff ∧
      ∀ rival : Kernel.Agent fixed, ExperienceFree rival →
        classStreamSum (campaignClass family length slots) assignments pay rival cutoff horizon <
          classStreamSum (campaignClass family length slots) assignments pay
            (frozen.toCostedPolyAgent read).toKernel.agent cutoff horizon

theorem StoredThreeAxisBigCampaign.tightInhabited {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    ∃ code : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount,
      StoredCodeWithin read budget code := by
  obtain ⟨learner, hFits, _⟩ := c.learnerBeatsAllMemoryWindow
  exact ⟨learner, hFits⟩

theorem StoredThreeAxisBigCampaign.storedGap {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    StoredResourceGap read
      (fun agent => classStreamSum (campaignClass c.family length slots) c.assignments c.pay
        agent.toKernel 0 horizon)
      budget looseBudget := by
  obtain ⟨loose, hFits, hBeats⟩ := c.looseBeatsAllMemory
  exact ⟨c.budgetOrder, loose, hFits, fun bounded hBFit =>
    hBeats (bounded.toCostedPolyAgent read).toKernel.agent hBFit.toKernel_memoryWithin⟩

theorem StoredThreeAxisBigCampaign.windowNeverFinished_open {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    WindowNeverFinished (campaignClass c.family length slots)
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      budget.mutableMemoryBits cutoff horizon windowWidth := by
  obtain ⟨learner, hFits, hBeats, _⟩ := c.learnerBeatsAllMemoryWindow
  exact ⟨by have := c.postCutoffCausalRoom; omega,
    (learner.toCostedPolyAgent read).toKernel.agent, hFits.toKernel_memoryWithin, hBeats⟩

theorem StoredThreeAxisBigCampaign.windowNeverFinished_stored {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    WindowNeverFinished (campaignClass c.family length slots)
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      ⟨budget.mutableMemoryBits, budget.staticCodeBits, budget.maxWorkPerStep⟩
      cutoff horizon windowWidth := by
  obtain ⟨learner, hFits, hBeats, _⟩ := c.learnerBeatsAllMemoryWindow
  exact ⟨by have := c.postCutoffCausalRoom; omega,
    (learner.toCostedPolyAgent read).toKernel.agent,
    storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hFits,
    fun rival hRival hFroz => hBeats rival hRival.memoryWithin hFroz⟩

theorem StoredThreeAxisBigCampaign.declaredPartitionNeverFinished_open
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    DeclaredPartitionNeverFinished (campaignClass c.family length slots)
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      budget.mutableMemoryBits cutoff horizon windowWidth :=
  c.windowNeverFinished_open.toDeclaredPartitionNeverFinished

theorem StoredThreeAxisBigCampaign.declaredPartitionNeverFinished_stored
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    DeclaredPartitionNeverFinished (campaignClass c.family length slots)
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      ⟨budget.mutableMemoryBits, budget.staticCodeBits, budget.maxWorkPerStep⟩
      cutoff horizon windowWidth :=
  c.windowNeverFinished_stored.toDeclaredPartitionNeverFinished

theorem StoredThreeAxisBigCampaign.perceptWindowNeverFinished_open
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    PerceptWindowNeverFinished (campaignClass c.family length slots)
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      budget.mutableMemoryBits cutoff horizon := by
  obtain ⟨learner, hFits, _, hBeats⟩ := c.learnerBeatsAllMemoryWindow
  exact ⟨by have := c.postCutoffCausalRoom; omega,
    (learner.toCostedPolyAgent read).toKernel.agent, hFits.toKernel_memoryWithin, hBeats⟩

theorem StoredThreeAxisBigCampaign.perceptWindowNeverFinished_stored
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    PerceptWindowNeverFinished (campaignClass c.family length slots)
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent
          startStep horizon)
      ⟨budget.mutableMemoryBits, budget.staticCodeBits, budget.maxWorkPerStep⟩
      cutoff horizon := by
  obtain ⟨learner, hFits, _, hBeats⟩ := c.learnerBeatsAllMemoryWindow
  exact ⟨by have := c.postCutoffCausalRoom; omega,
    (learner.toCostedPolyAgent read).toKernel.agent,
    storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hFits,
    fun win rival hRival hFroz => hBeats win rival hRival.memoryWithin hFroz⟩

def StoredThreeAxisBigCampaign.toOpenStationaryBigCampaign {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    OpenStationaryBigCampaign fixed budget.mutableMemoryBits looseBudget.mutableMemoryBits
      denom length slots margin cutoff horizon where
  family := c.family
  goals := c.goals
  cover := c.cover
  pay := c.pay
  assignments := c.assignments
  assignmentsDistinct := c.assignmentsDistinct
  cutoffPos := c.cutoffPos
  postCutoffCausalRoom := c.postCutoffCausalRoom
  twoCycles := c.twoCycles
  horizonFitsBits := c.horizonFitsBits
  concealed := c.concealed
  beyond := c.beyond
  beyondCoverEq := c.beyondCoverEq
  beyondMembersEq := c.beyondMembersEq
  assignmentsInMembers := c.assignmentsInMembers
  assignmentsComplete := c.assignmentsComplete
  payLow := c.payLow
  payHigh := c.payHigh
  payGap := c.payGap
  payAligned := c.payAligned
  gap :=
    { looser := c.budgetOrder.1
      monotone := fun _ _ _ hLe hFit => hFit.mono hLe
      strictlyBetter := by
        obtain ⟨loose, hFits, hBeats⟩ := c.looseBeatsAllMemory
        exact ⟨(loose.toCostedPolyAgent read).toKernel.agent, hFits.toKernel_memoryWithin,
          hBeats⟩ }
  neverFinished := c.windowNeverFinished_open.toNeverFinished
  frozenBeatsExperienceFree := by
    obtain ⟨frozen, hFits, hFroz, hBeats⟩ := c.frozenBeatsExperienceFree
    exact ⟨(frozen.toCostedPolyAgent read).toKernel.agent, hFits.toKernel_memoryWithin,
      hFroz, hBeats⟩

def StoredThreeAxisBigCampaign.toStationaryBigCampaign {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    StationaryBigCampaign fixed (storedCircuitKernelClass fixed obsCount read).toParameterizedClass
      ⟨budget.mutableMemoryBits, budget.staticCodeBits, budget.maxWorkPerStep⟩
      ⟨looseBudget.mutableMemoryBits, looseBudget.staticCodeBits, looseBudget.maxWorkPerStep⟩
      denom length slots margin cutoff horizon where
  family := c.family
  goals := c.goals
  cover := c.cover
  pay := c.pay
  assignments := c.assignments
  assignmentsDistinct := c.assignmentsDistinct
  concealed := c.concealed
  beyond := c.beyond
  gap :=
    { looser := ⟨c.budgetOrder.1, c.budgetOrder.2.1, c.budgetOrder.2.2⟩
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        obtain ⟨loose, hFits, hBeats⟩ := c.looseBeatsAllMemory
        exact ⟨(loose.toCostedPolyAgent read).toKernel.agent,
          storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hFits,
          fun bounded hFit => hBeats bounded hFit.memoryWithin⟩ }
  neverFinished := c.windowNeverFinished_stored.toNeverFinished

theorem StoredThreeAxisBigCampaign.bits_pos {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    1 ≤ budget.mutableMemoryBits :=
  c.toOpenStationaryBigCampaign.bits_pos

theorem StoredThreeAxisBigCampaign.mutableBits_lt_loose {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    budget.mutableMemoryBits < looseBudget.mutableMemoryBits :=
  c.toOpenStationaryBigCampaign.bits_lt_looseBits

theorem StoredThreeAxisBigCampaign.two_le_cutoff {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    2 ≤ cutoff :=
  c.toOpenStationaryBigCampaign.two_le_cutoff

theorem StoredThreeAxisBigCampaign.assignments_length_eq {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    c.assignments.length = c.concealed.members.card ^ (slots + 1) :=
  c.toOpenStationaryBigCampaign.assignments_length_eq

theorem StoredThreeAxisBigCampaign.beyond_lt_assignments_length {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    2 ^ (budget.mutableMemoryBits + margin) * c.cover ^ (slots + 1) < c.assignments.length :=
  c.toOpenStationaryBigCampaign.beyond_lt_assignments_length

theorem StoredThreeAxisBigCampaign.three_way_post_cutoff_separation {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {budget looseBudget : StoredResourceBudget}
    {denom length slots margin cutoff horizon windowWidth : Nat}
    (c : StoredThreeAxisBigCampaign fixed obsCount read budget looseBudget
      denom length slots margin cutoff horizon windowWidth) :
    ∃ (frozen learner : StoredCircuitCode (PolyInterface.ofFixed fixed) obsCount),
      StoredCodeWithin read budget frozen ∧
      FreezesOnClass (campaignClass c.family length slots)
        (frozen.toCostedPolyAgent read).toKernel.agent cutoff ∧
      StoredCodeWithin read budget learner ∧
      ¬ FreezesWithRecentWindowOnClass (campaignClass c.family length slots)
        (learner.toCostedPolyAgent read).toKernel.agent cutoff windowWidth ∧
      ¬ FreezesOnClass (campaignClass c.family length slots)
        (learner.toCostedPolyAgent read).toKernel.agent cutoff ∧
      ¬ ExperienceFree (learner.toCostedPolyAgent read).toKernel.agent ∧
      (∀ rival : Kernel.Agent fixed, ExperienceFree rival →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay rival cutoff
            horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay
            (frozen.toCostedPolyAgent read).toKernel.agent cutoff horizon) ∧
      classStreamSum (campaignClass c.family length slots) c.assignments c.pay
          (frozen.toCostedPolyAgent read).toKernel.agent cutoff horizon <
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay
          (learner.toCostedPolyAgent read).toKernel.agent cutoff horizon := by
  obtain ⟨frozen, hFFit, hFFroz, hFBeats⟩ := c.frozenBeatsExperienceFree
  obtain ⟨learner, hLFit, hLBeats, _⟩ := c.learnerBeatsAllMemoryWindow
  have hLNotWin : ¬ FreezesWithRecentWindowOnClass (campaignClass c.family length slots)
      (learner.toCostedPolyAgent read).toKernel.agent cutoff windowWidth :=
    fun hW => lt_irrefl _ (hLBeats _ hLFit.toKernel_memoryWithin hW)
  have hLNotFroz : ¬ FreezesOnClass (campaignClass c.family length slots)
      (learner.toCostedPolyAgent read).toKernel.agent cutoff :=
    fun hF => hLNotWin ((FreezesOnClass.freezesWithRecentWindow_zero hF).mono_window
      (Nat.zero_le _))
  have hLNotFree : ¬ ExperienceFree (learner.toCostedPolyAgent read).toKernel.agent :=
    fun hE => hLNotFroz (hE.freezesOnClass _ cutoff)
  exact ⟨frozen, learner, hFFit, hFFroz, hLFit, hLNotWin, hLNotFroz, hLNotFree, hFBeats,
    hLBeats _ hFFit.toKernel_memoryWithin
      ((FreezesOnClass.freezesWithRecentWindow_zero hFFroz).mono_window (Nat.zero_le _))⟩

structure StoredThreeAxisScalingFamily (fixed : Features.Interface) (obsCount : Nat)
    (read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool)
    (minBits denom margin : Nat) where
  positive : 1 ≤ minBits
  tightBudget : Nat → StoredResourceBudget
  tightBitsEq : ∀ bits, (tightBudget bits).mutableMemoryBits = bits
  looseBudget : Nat → StoredResourceBudget
  length : Nat → Nat
  slots : Nat → Nat
  cutoff : Nat → Nat
  horizon : Nat → Nat
  windowWidth : Nat → Nat
  campaignAt : (bits : Nat) → minBits ≤ bits →
    StoredThreeAxisBigCampaign fixed obsCount read (tightBudget bits) (looseBudget bits)
      denom (length bits) (slots bits) margin (cutoff bits) (horizon bits) (windowWidth bits)
  vanishing : ∀ q : Nat, ∃ threshold : Nat, ∀ (bits : Nat) (h : minBits ≤ bits),
    threshold ≤ bits →
      0 < (campaignAt bits h).concealed.members.card ∧
      q * (campaignAt bits h).cover ≤ (campaignAt bits h).concealed.members.card
  windowGrows : ∀ w : Nat, ∃ threshold : Nat, ∀ bits : Nat,
    threshold ≤ bits → w ≤ windowWidth bits

def castOpenCampaignBits {fixed : Features.Interface}
    {b₁ b₂ looseBits denom length slots margin cutoff horizon : Nat}
    (hEq : b₁ = b₂)
    (c : OpenStationaryBigCampaign fixed b₁ looseBits denom length slots margin cutoff horizon) :
    OpenStationaryBigCampaign fixed b₂ looseBits denom length slots margin cutoff horizon := by
  subst hEq; exact c

theorem castOpenCampaignBits_card {fixed : Features.Interface}
    {b₁ b₂ looseBits denom length slots margin cutoff horizon : Nat}
    (hEq : b₁ = b₂)
    (c : OpenStationaryBigCampaign fixed b₁ looseBits denom length slots margin cutoff horizon) :
    (castOpenCampaignBits hEq c).concealed.members.card = c.concealed.members.card ∧
    (castOpenCampaignBits hEq c).cover = c.cover := by
  subst hEq; exact ⟨rfl, rfl⟩

def StoredThreeAxisScalingFamily.toOpenBigScalingFamily {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {minBits denom margin : Nat}
    (fam : StoredThreeAxisScalingFamily fixed obsCount read minBits denom margin) :
    OpenBigScalingFamily fixed minBits denom margin where
  positive := fam.positive
  looseBits := fun bits => (fam.looseBudget bits).mutableMemoryBits
  length := fam.length
  slots := fam.slots
  cutoff := fam.cutoff
  horizon := fam.horizon
  campaignAt := fun bits h =>
    castOpenCampaignBits (fam.tightBitsEq bits) (fam.campaignAt bits h).toOpenStationaryBigCampaign
  vanishing := fun q => by
    obtain ⟨threshold, hBnd⟩ := fam.vanishing q
    refine ⟨threshold, fun bits h hGe => ?_⟩
    obtain ⟨hCard, hCov⟩ := castOpenCampaignBits_card (fam.tightBitsEq bits)
      (fam.campaignAt bits h).toOpenStationaryBigCampaign
    rw [hCard, hCov]
    exact hBnd bits h hGe

theorem StoredThreeAxisScalingFamily.vanishingShare_along {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {minBits denom margin : Nat}
    (fam : StoredThreeAxisScalingFamily fixed obsCount read minBits denom margin)
    (seq : Nat → Nat) (admitted : ∀ n, minBits ≤ seq n)
    (grows : ∀ k, ∃ start, ∀ n, start ≤ n → k ≤ seq n) :
    VanishingShare
      (fun n => (fam.campaignAt (seq n) (admitted n)).cover)
      (fun n => (fam.campaignAt (seq n) (admitted n)).concealed.members.card) := by
  intro q
  obtain ⟨threshold, hBound⟩ := fam.vanishing q
  obtain ⟨start, hGrow⟩ := grows threshold
  exact ⟨start, fun n hn => hBound (seq n) (admitted n) (hGrow n hn)⟩

theorem StoredThreeAxisScalingFamily.windowNeverFinished_at {fixed : Features.Interface}
    {obsCount : Nat} {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {minBits denom margin : Nat}
    (fam : StoredThreeAxisScalingFamily fixed obsCount read minBits denom margin)
    (bits : Nat) (h : minBits ≤ bits) :
    WindowNeverFinished
      (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum
          (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
          (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay agent
          startStep (fam.horizon bits))
      ⟨(fam.tightBudget bits).mutableMemoryBits,
        (fam.tightBudget bits).staticCodeBits,
        (fam.tightBudget bits).maxWorkPerStep⟩
      (fam.cutoff bits) (fam.horizon bits) (fam.windowWidth bits) :=
  (fam.campaignAt bits h).windowNeverFinished_stored

theorem StoredThreeAxisScalingFamily.declaredPartitionNeverFinished_at
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {minBits denom margin : Nat}
    (fam : StoredThreeAxisScalingFamily fixed obsCount read minBits denom margin)
    (bits : Nat) (h : minBits ≤ bits) :
    DeclaredPartitionNeverFinished
      (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum
          (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
          (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay agent
          startStep (fam.horizon bits))
      ⟨(fam.tightBudget bits).mutableMemoryBits,
        (fam.tightBudget bits).staticCodeBits,
        (fam.tightBudget bits).maxWorkPerStep⟩
      (fam.cutoff bits) (fam.horizon bits) (fam.windowWidth bits) :=
  (fam.campaignAt bits h).declaredPartitionNeverFinished_stored

theorem StoredThreeAxisScalingFamily.perceptWindowNeverFinished_at
    {fixed : Features.Interface} {obsCount : Nat}
    {read : PolyPercept (PolyInterface.ofFixed fixed) → Fin obsCount → Bool}
    {minBits denom margin : Nat}
    (fam : StoredThreeAxisScalingFamily fixed obsCount read minBits denom margin)
    (bits : Nat) (h : minBits ≤ bits) :
    PerceptWindowNeverFinished
      (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
      (WithinResourceBudget (storedCircuitKernelClass fixed obsCount read).toParameterizedClass)
      (fun startStep agent =>
        classStreamSum
          (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
          (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay agent
          startStep (fam.horizon bits))
      ⟨(fam.tightBudget bits).mutableMemoryBits,
        (fam.tightBudget bits).staticCodeBits,
        (fam.tightBudget bits).maxWorkPerStep⟩
      (fam.cutoff bits) (fam.horizon bits) :=
  (fam.campaignAt bits h).perceptWindowNeverFinished_stored

theorem codeDoorsTwo :
    2 ≤ (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat := by
  decide

theorem codeDoorsQuietHitSameFrame :
    { codeDoorsQuietPercept.frame with achieved := false } =
      { codeDoorsHitPercept.frame with achieved := false } := rfl

theorem hitCodeDoors_payAligned (width : Nat) :
    ∀ index ∈ (Finset.univ : Finset (Fin (2 ^ width))), ∀ state,
      Reachable ((hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept width).world index)
        ((hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept width).start index) state →
        (((hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept width index).satisfied
            state →
          hitPay (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
            (((hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept width).world index).percept
              state) = 1) ∧
        (¬ (hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept width index).satisfied
            state →
          hitPay (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
            (((hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept width).world index).percept
              state) = 0)) := by
  intro index _ state _
  constructor
  · intro hSat
    unfold hitCodeDoorsGoals at hSat
    dsimp only at hSat
    unfold hitPay hitCodeDoors hitCodeWorld
    simp [hSat, rewardHitProbe_hit]
  · intro hNot
    unfold hitCodeDoorsGoals at hNot
    dsimp only at hNot
    unfold hitPay hitCodeDoors hitCodeWorld
    simp [hNot, rewardHitProbe_quiet]

def hitCodeDoors_beyondAt (bits : Nat) (hBits : 12 ≤ bits) :
    FeasibleBeyondCapacity
      (hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits))
      (hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits))
      (campaignWidth bits) (campaignSlots bits) bits 1 where
  reference := codeWorld codeDoorsKernelIface codeDoorsQuietPercept
  origin := (0, 0)
  conceals := hitCodeDoors_conceals codeDoorsQuietPercept codeDoorsHitPercept
    (by have := campaignWidth_ge_fourteen bits hBits; omega)
  cover := 1
  covered := hitCodeDoors_covered codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits)
  members := Finset.univ
  distinct := hitCodeDoors_distinct codeDoorsTwo codeDoorsQuietPercept codeDoorsHitPercept
    (by have := campaignWidth_ge_fourteen bits hBits; omega)
  beyond := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one, ← Nat.pow_mul]
    have hW := campaignWidth_ge_fourteen bits hBits
    have hS := bits_add_one_le_campaignSlots bits
    have hExp : bits + 1 < campaignWidth bits * (campaignSlots bits + 1) := by
      have h1 : 1 * (campaignSlots bits + 1) ≤ campaignWidth bits * (campaignSlots bits + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hExp
  feasible := fun target _ =>
    hitCodeDoors_feasible codeDoorsTwo codeDoorsQuietPercept codeDoorsHitPercept
      (by have := campaignWidth_ge_fourteen bits hBits; omega) target

theorem hitAllAssignments_mem_all (width slots : Nat)
    (a : Fin (slots + 1) → Fin (2 ^ width)) : a ∈ hitAllAssignments width slots := by
  unfold hitAllAssignments
  exact Finset.mem_toList.mpr (Finset.mem_univ a)

noncomputable def hitCodeDoors_storedThreeAxisBigCampaign (bits : Nat) (hBits : 12 ≤ bits) :
    StoredThreeAxisBigCampaign codeDoorsKernelIface 1 (rewardHitProbe codeDoorsKernelIface)
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      ⟨cBits (campaignLogParam bits) + (2 ^ campaignLogParam bits - 1),
        campaignCodeBudget bits, campaignWorkBudget bits⟩
      defaultShareDenom (campaignWidth bits) (campaignSlots bits) 1
      (campaignCutoff bits) (campaignHorizon bits) (campaignWindowWidth bits) where
  family := hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits)
  goals := hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits)
  cover := 1
  pay := hitPay (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
  assignments := hitAllAssignments (campaignWidth bits) (campaignSlots bits)
  assignmentsDistinct := hitAllAssignments_nodup _ _
  cutoffPos := by unfold campaignCutoff; omega
  postCutoffCausalRoom := by
    have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
    have hWGe14' : 14 ≤ 2 ^ campaignLogParam bits - 2 := hWGe14
    have h1 : campaignCutoff bits + 2 < 2 * 15 * (campaignWidth bits + 1) := by
      unfold campaignCutoff; omega
    have hMul : 2 * 15 * (campaignWidth bits + 1) ≤ campaignHorizon bits := by
      unfold campaignHorizon campaignSlots
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    exact lt_of_lt_of_le h1 hMul
  twoCycles := le_rfl
  horizonFitsBits := campaignHorizon_le_two_pow bits hBits
  windowPos := by
    have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
    have hWGe14' : 14 ≤ 2 ^ campaignLogParam bits - 2 := hWGe14
    unfold campaignWindowWidth campaignSlots
    exact Nat.mul_pos (by omega) (by omega)
  concealed := hitCodeDoors_concealed10 codeDoorsKernelIface codeDoorsTwo
    codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth bits)
    (by have := campaignWidth_ge_fourteen bits hBits; omega)
  beyond := hitCodeDoors_beyondAt bits hBits
  beyondCoverEq := rfl
  beyondMembersEq := rfl
  assignmentsInMembers := fun _ _ _ => Finset.mem_univ _
  assignmentsComplete := fun a _ => hitAllAssignments_mem_all _ _ a
  payLow := 0
  payHigh := 1
  payGap := zero_lt_one
  payAligned := hitCodeDoors_payAligned (campaignWidth bits)
  budgetOrder := ⟨by
    have hPowGt : bits + 2 < 2 ^ campaignLogParam bits := two_pow_campaignLogParam_gt bits
    change bits ≤ cBits (campaignLogParam bits) + (2 ^ campaignLogParam bits - 1)
    unfold cBits
    omega, le_rfl, le_rfl⟩
  looseBeatsAllMemory := by
    let b := campaignLogParam bits
    have hb4 : 4 ≤ b := campaignLogParam_ge_four bits hBits
    have hb2 : 2 ≤ b := by omega
    have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
    have hSmall : bits < campaignSlots bits + 1 := by
      have := bits_add_one_le_campaignSlots bits; omega
    have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
    let looseCode := looseStoredCode (iface := PolyInterface.ofFixed codeDoorsKernelIface)
      codeDoorsTwo (0 : Fin 1) b hb2
    have hLooseWithin : StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
        ⟨cBits b + (2 ^ b - 1), campaignCodeBudget bits, campaignWorkBudget bits⟩ looseCode :=
      ⟨le_rfl, (looseStoredCode_codeBits_le codeDoorsTwo 0 b hb2).trans (Nat.le_max_right _ _),
        (looseStoredCode_workWithin codeDoorsTwo
          (rewardHitProbe codeDoorsKernelIface) 0 b hb2).mono (by
            dsimp only; rw [hAct2]; unfold campaignWorkBudget; omega)⟩
    refine ⟨looseCode, hLooseWithin, fun bounded hMem => ?_⟩
    have hScore := looseStoredCode_classStreamSum codeDoorsTwo
      (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
      rewardHitProbe_quiet rewardHitProbe_hit b hb2
    have hLt := hit_memoryWithin_classStreamSum_lt codeDoorsQuietPercept codeDoorsHitPercept
      (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
      rewardHitProbe_quiet rewardHitProbe_hit (campaignWidth bits) (campaignSlots bits)
      bits (by omega) hSmall bounded hMem
    exact hLt.trans_eq hScore.symm
  learnerBeatsAllMemoryWindow := by
    let b := campaignLogParam bits
    have hb4 : 4 ≤ b := campaignLogParam_ge_four bits hBits
    have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
    have hWEven : campaignWidth bits % 2 = 0 := campaignWidth_even bits hBits
    have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
    let parityCode := parityStoredLearnerCode (iface := PolyInterface.ofFixed codeDoorsKernelIface)
      codeDoorsTwo (0 : Fin 1)
    have hParityWithin : StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
        ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩ parityCode := by
      refine ⟨by change 1 ≤ bits; omega, ?_, ?_⟩
      · refine (parityStoredLearnerCode_codeBits_le codeDoorsTwo 0).trans ?_
        have hL : 80 ≤ looseCodeBitsBound b 0 := by unfold looseCodeBitsBound; omega
        exact (show parityStoredLearnerCodeBitsBound 0 ≤ looseCodeBitsBound b 0 by
          unfold parityStoredLearnerCodeBitsBound; exact hL).trans (Nat.le_max_right _ _)
      · exact (parityStoredLearnerCode_workWithin codeDoorsTwo
          (rewardHitProbe codeDoorsKernelIface) 0).mono (by
            dsimp only; rw [hAct2]; unfold campaignWorkBudget; omega)
    have hLearner := parityStoredLearner_classStreamSum_from_slot1_gt_window codeDoorsTwo
      (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
      rewardHitProbe_quiet rewardHitProbe_hit (campaignWidth bits) (campaignSlots bits)
      (by omega) rfl hWEven
    refine ⟨parityCode, hParityWithin, ?_, ?_⟩
    · intro rival _ hFroz
      have hRival := hit_freezesWithRecentWindow_from_slot1_le codeDoorsQuietPercept
        codeDoorsHitPercept
        (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
        rewardHitProbe_quiet rewardHitProbe_hit
        (campaignWidth bits) (campaignSlots bits) (campaignWindowWidth bits)
        (by omega) (by unfold campaignSlots campaignWidth at *; omega) le_rfl rival hFroz
      exact lt_of_le_of_lt hRival hLearner
    · intro win rival _ hFroz
      have hRival := hit_freezesWithWindow_from_slot1_le codeDoorsQuietPercept
        codeDoorsHitPercept
        (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
        rewardHitProbe_quiet rewardHitProbe_hit
        codeDoorsQuietHitSameFrame (campaignWidth bits) (campaignSlots bits)
        (by omega) win rival hFroz
      have hNonNeg : (0 : ℚ) ≤
          3 * ((campaignSlots bits : Nat) : ℚ) ^ 2 *
            (((2 ^ campaignWidth bits : Nat) : ℚ) ^ (campaignSlots bits - 1)) :=
        mul_nonneg (mul_nonneg (by exact_mod_cast (Nat.zero_le 3)) (sq_nonneg _))
          (pow_nonneg (by exact_mod_cast (Nat.zero_le _)) _)
      exact lt_of_le_of_lt (hRival.trans (le_add_of_nonneg_right hNonNeg)) hLearner
  frozenBeatsExperienceFree := by
    let b := campaignLogParam bits
    have hb4 : 4 ≤ b := campaignLogParam_ge_four bits hBits
    have hb2 : 2 ≤ b := by omega
    have h2b3 : 2 * b + 3 ≤ bits := two_mul_campaignLogParam_add_three_le bits hBits
    have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
    let isHit : Features.Percept codeDoorsKernelIface → Bool :=
      fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0
    let frozenCode := frozenStoredCode (iface := PolyInterface.ofFixed codeDoorsKernelIface)
      codeDoorsTwo (0 : Fin 1) b hb2
    have hFrozenWithin : StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
        ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩ frozenCode := by
      refine ⟨by change cBits b + 1 ≤ bits; unfold cBits; omega, ?_, ?_⟩
      · refine (frozenStoredCode_codeBits_le codeDoorsTwo 0 b hb2).trans ?_
        have hFL : frozenCodeBitsBound b 0 ≤ windowLoopholeCodeBitsBound b 0 := by
          unfold frozenCodeBitsBound windowLoopholeCodeBitsBound; omega
        exact hFL.trans (Nat.le_max_left _ _)
      · exact (frozenStoredCode_workWithin codeDoorsTwo
          (rewardHitProbe codeDoorsKernelIface) 0 b hb2).mono (by
            dsimp only; rw [hAct2]; unfold campaignWorkBudget; omega)
    refine ⟨frozenCode, hFrozenWithin,
      frozenStoredCode_freezes_after_slot0 codeDoorsTwo (rewardHitProbe codeDoorsKernelIface)
        0 codeDoorsQuietPercept codeDoorsHitPercept rewardHitProbe_quiet rewardHitProbe_hit b hb2,
      fun rival hFree => ?_⟩
    have hR := hit_experienceFree_classStreamSum_from_slot1_eq codeDoorsQuietPercept
      codeDoorsHitPercept isHit rewardHitProbe_quiet rewardHitProbe_hit
      (2 ^ b - 2) (2 ^ b - 2) rival hFree
    have hF := frozenStoredCode_classStreamSum_from_slot1 codeDoorsTwo
      (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
      rewardHitProbe_quiet rewardHitProbe_hit b hb2
    change classStreamSum (campaignClass (hitCodeDoors codeDoorsQuietPercept
        codeDoorsHitPercept (2 ^ b - 2)) (2 ^ b - 2) (2 ^ b - 2))
      (hitAllAssignments (2 ^ b - 2) (2 ^ b - 2)) (hitPay isHit) rival
      (2 ^ b - 2 + 1) (2 * (2 ^ b - 2 + 1) * (2 ^ b - 2 + 1)) <
      classStreamSum (campaignClass (hitCodeDoors codeDoorsQuietPercept
        codeDoorsHitPercept (2 ^ b - 2)) (2 ^ b - 2) (2 ^ b - 2))
      (hitAllAssignments (2 ^ b - 2) (2 ^ b - 2)) (hitPay isHit)
      (frozenCode.toCostedPolyAgent (rewardHitProbe codeDoorsKernelIface)).toKernel.agent
      (2 ^ b - 2 + 1) (2 * (2 ^ b - 2 + 1) * (2 ^ b - 2 + 1))
    rw [hR, hF]
    have hBasePos : (0 : ℚ) < ((2 ^ (2 ^ b - 2) : Nat) : ℚ) := by
      exact_mod_cast (Nat.pow_pos (by decide : 0 < 2) (n := 2 ^ b - 2))
    have hPowPos : (0 : ℚ) < (((2 ^ (2 ^ b - 2) : Nat) : ℚ) ^ (2 ^ b - 2)) :=
      pow_pos hBasePos _
    exact mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) hPowPos

theorem windowLoophole_refutes_allMemoryFreezing (bits : Nat) (hBits : 12 ≤ bits) :
    let b := campaignLogParam bits
    let hb2 : 2 ≤ b := (by have := campaignLogParam_ge_four bits hBits; omega)
    let w := campaignWidth bits
    let fam := hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept w
    let isHit : Features.Percept codeDoorsKernelIface → Bool :=
      fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0
    let loopholeCode := windowLoopholeStoredCode
      (iface := PolyInterface.ofFixed codeDoorsKernelIface) codeDoorsTwo (0 : Fin 1) b hb2
    let loopholeAgent := (loopholeCode.toCostedPolyAgent
      (rewardHitProbe codeDoorsKernelIface)).toKernel.agent
    let learnerCode := parityStoredLearnerCode
      (iface := PolyInterface.ofFixed codeDoorsKernelIface) codeDoorsTwo (0 : Fin 1)
    let learnerAgent := (learnerCode.toCostedPolyAgent
      (rewardHitProbe codeDoorsKernelIface)).toKernel.agent
    StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩ loopholeCode ∧
    (¬ FreezesOnClass (campaignClass fam w w) loopholeAgent (w + 1) ∧
      ¬ ExperienceFree loopholeAgent) ∧
    (∃ (f g : Fin (w + 1) → Fin (2 ^ w)) (tPost : Nat),
      w + 1 ≤ tPost ∧ tPost < 2 * (w + 1) * (w + 1) ∧
      (∀ t, t ≤ w + 1 →
        Kernel.loop (campaign fam w w f) loopholeAgent (campaignStart fam w w f) t =
          Kernel.loop (campaign fam w w g) loopholeAgent (campaignStart fam w w g) t) ∧
      Kernel.actionAt (campaign fam w w f) loopholeAgent (campaignStart fam w w f) tPost ≠
        Kernel.actionAt (campaign fam w w g) loopholeAgent (campaignStart fam w w g)
          tPost) ∧
    (FreezesWithRecentWindowOnClass (campaignClass fam w w) loopholeAgent (w + 1) 1 ∧
      DeclaredWindowFrozenOnClass (campaignClass fam w w) loopholeAgent (w + 1) 1 ∧
      PolyDeclaredWindowFrozenOnClass (PolyWorldClass.ofKernel (campaignClass fam w w))
        (loopholeCode.toCostedPolyAgent (rewardHitProbe codeDoorsKernelIface)).agent (w + 1) 1) ∧
    (∀ rival : Kernel.Agent codeDoorsKernelIface, ExperienceFree rival →
      classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) rival (w + 1)
          (campaignHorizon bits) <
        classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) loopholeAgent
          (w + 1) (campaignHorizon bits)) ∧
    classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) loopholeAgent
        (w + 1) (campaignHorizon bits) <
      classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) learnerAgent
        (w + 1) (campaignHorizon bits) := by
  dsimp only
  let b := campaignLogParam bits
  have hb4 : 4 ≤ b := campaignLogParam_ge_four bits hBits
  have hb2 : 2 ≤ b := by omega
  have h2b3 : 2 * b + 3 ≤ bits := two_mul_campaignLogParam_add_three_le bits hBits
  have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
  have hWEven : campaignWidth bits % 2 = 0 := campaignWidth_even bits hBits
  have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
  let isHit : Features.Percept codeDoorsKernelIface → Bool :=
    fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0
  have hDecl := windowLoophole_declaredWindowFrozen codeDoorsTwo
    (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
    rewardHitProbe_quiet rewardHitProbe_hit b hb2
  have hPolyDecl := windowLoophole_polyDeclaredWindowFrozen codeDoorsTwo
    (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
    rewardHitProbe_quiet rewardHitProbe_hit b hb2
  have hScoreW := windowLoophole_classStreamSum_from_slot1 codeDoorsTwo
    (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
    rewardHitProbe_quiet rewardHitProbe_hit b hb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by change cBits b + 2 ≤ bits; unfold cBits; omega,
      (windowLoopholeStoredCode_codeBits_le codeDoorsTwo 0 b hb2).trans (Nat.le_max_left _ _),
      (windowLoopholeStoredCode_workWithin codeDoorsTwo
        (rewardHitProbe codeDoorsKernelIface) 0 b hb2).mono (by
          dsimp only; rw [hAct2]; unfold campaignWorkBudget; omega)⟩
  · exact windowLoophole_not_freezesOnClass codeDoorsTwo (rewardHitProbe codeDoorsKernelIface)
      0 codeDoorsQuietPercept codeDoorsHitPercept rewardHitProbe_quiet rewardHitProbe_hit b hb2
  · exact windowLoophole_action_visible_post_cutoff codeDoorsTwo
      (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
      rewardHitProbe_quiet rewardHitProbe_hit b hb2
  · exact ⟨hDecl.freezesWithRecentWindowOnClass, hDecl, hPolyDecl⟩
  · intro rival hFree
    have hR := hit_experienceFree_classStreamSum_from_slot1_eq codeDoorsQuietPercept
      codeDoorsHitPercept isHit rewardHitProbe_quiet rewardHitProbe_hit
      (2 ^ b - 2) (2 ^ b - 2) rival hFree
    have hBasePos : (0 : ℚ) < ((2 ^ (2 ^ b - 2) : Nat) : ℚ) := by
      exact_mod_cast (Nat.pow_pos (by decide : 0 < 2) (n := 2 ^ b - 2))
    have hPowPos : (0 : ℚ) < (((2 ^ (2 ^ b - 2) : Nat) : ℚ) ^ (2 ^ b - 2)) :=
      pow_pos hBasePos _
    have hCmp : (2 * (((2 ^ b - 2) + 1 : Nat) : ℚ) - 1) *
        (((2 ^ (2 ^ b - 2) : Nat) : ℚ) ^ (2 ^ b - 2)) <
        2 * (((2 ^ b - 2) + 1 : Nat) : ℚ) * (((2 ^ (2 ^ b - 2) : Nat) : ℚ) ^ (2 ^ b - 2)) :=
      mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) hPowPos
    exact (hR.trans_lt hCmp).trans_eq hScoreW.symm
  · have hWGe14' : 14 ≤ 2 ^ b - 2 := hWGe14
    have hLearner := parityStoredLearner_classStreamSum_from_slot1_gt_window codeDoorsTwo
      (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
      rewardHitProbe_quiet rewardHitProbe_hit (2 ^ b - 2) (2 ^ b - 2)
      (by omega) rfl hWEven
    have hNonNeg : (0 : ℚ) ≤
        3 * ((2 ^ b - 2 : Nat) : ℚ) ^ 2 *
          (((2 ^ (2 ^ b - 2) : Nat) : ℚ) ^ (2 ^ b - 2 - 1)) :=
      mul_nonneg (mul_nonneg (by exact_mod_cast (Nat.zero_le 3)) (sq_nonneg _))
        (pow_nonneg (by exact_mod_cast (Nat.zero_le _)) _)
    exact hScoreW.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right hNonNeg) hLearner)

noncomputable def hitCodeDoors_storedThreeAxisScalingFamily :
    StoredThreeAxisScalingFamily codeDoorsKernelIface 1
      (rewardHitProbe codeDoorsKernelIface) 12 defaultShareDenom 1 where
  positive := by decide
  tightBudget := fun bits => ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
  tightBitsEq := fun _ => rfl
  looseBudget := fun bits =>
    ⟨cBits (campaignLogParam bits) + (2 ^ campaignLogParam bits - 1),
      campaignCodeBudget bits, campaignWorkBudget bits⟩
  length := campaignWidth
  slots := campaignSlots
  cutoff := campaignCutoff
  horizon := campaignHorizon
  windowWidth := campaignWindowWidth
  campaignAt := hitCodeDoors_storedThreeAxisBigCampaign
  vanishing := fun q => ⟨q, fun bits _ hGe => by
    dsimp only [hitCodeDoors_storedThreeAxisBigCampaign, hitCodeDoors_concealed10]
    refine ⟨by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.pow_pos (by decide), ?_⟩
    rw [Nat.mul_one, Finset.card_univ, Fintype.card_fin]
    have hLt : q < 2 ^ q := Nat.lt_two_pow_self
    have hS : bits + 1 ≤ campaignWidth bits := bits_add_one_le_campaignSlots bits
    have hPow : 2 ^ q ≤ 2 ^ campaignWidth bits :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega⟩
  windowGrows := fun w => ⟨w, fun bits hGe => by
    unfold campaignWindowWidth campaignSlots campaignWidth
    have hS := bits_add_one_le_campaignSlots bits
    unfold campaignSlots at hS
    have hMul : (2 ^ campaignLogParam bits - 2) * 1 ≤
        (2 ^ campaignLogParam bits - 2) * (2 ^ campaignLogParam bits - 2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega⟩

noncomputable def hitCodeDoors_storedThreeAxisScalingFamily_open :
    OpenBigScalingFamily codeDoorsKernelIface 12 defaultShareDenom 1 :=
  hitCodeDoors_storedThreeAxisScalingFamily.toOpenBigScalingFamily

noncomputable def hitCodeDoors_stationaryBigCampaignAt (budget : ResourceBudget)
    (hLe : (⟨12, 80, 10⟩ : ResourceBudget).le budget) :
    StationaryBigCampaign codeDoorsKernelIface
      (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass
      budget
      ⟨max budget.mutableBits (cBits (campaignLogParam budget.mutableBits) +
          (2 ^ campaignLogParam budget.mutableBits - 1)),
        max budget.staticBits (looseCodeBitsBound (campaignLogParam budget.mutableBits) 0),
        max budget.workPerStep (2 + 13 * campaignLogParam budget.mutableBits + 24)⟩
      defaultShareDenom (campaignWidth budget.mutableBits) (campaignSlots budget.mutableBits) 1
      (campaignCutoff budget.mutableBits) (campaignHorizon budget.mutableBits) where
  family := hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept
    (campaignWidth budget.mutableBits)
  goals := hitCodeDoorsGoals codeDoorsQuietPercept codeDoorsHitPercept
    (campaignWidth budget.mutableBits)
  cover := 1
  pay := hitPay (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
  assignments := hitAllAssignments (campaignWidth budget.mutableBits)
    (campaignSlots budget.mutableBits)
  assignmentsDistinct := hitAllAssignments_nodup _ _
  concealed := hitCodeDoors_concealed10 codeDoorsKernelIface codeDoorsTwo
    codeDoorsQuietPercept codeDoorsHitPercept (campaignWidth budget.mutableBits)
    (by have := campaignWidth_ge_fourteen budget.mutableBits hLe.1; omega)
  beyond := hitCodeDoors_beyondAt budget.mutableBits hLe.1
  gap :=
    { looser := ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        let bits := budget.mutableBits
        let b := campaignLogParam bits
        have hBits : 12 ≤ bits := hLe.1
        have hb4 : 4 ≤ b := campaignLogParam_ge_four bits hBits
        have hb2 : 2 ≤ b := by omega
        have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
        have hSmall : bits < campaignSlots bits + 1 := by
          have := bits_add_one_le_campaignSlots bits; omega
        have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
        let looseCode := looseStoredCode (iface := PolyInterface.ofFixed codeDoorsKernelIface)
          codeDoorsTwo (0 : Fin 1) b hb2
        have hLooseWithin : StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
            ⟨max budget.mutableBits (cBits b + (2 ^ b - 1)),
              max budget.staticBits (looseCodeBitsBound b 0),
              max budget.workPerStep (2 + 13 * b + 24)⟩ looseCode :=
          ⟨Nat.le_max_right _ _,
            (looseStoredCode_codeBits_le codeDoorsTwo 0 b hb2).trans (Nat.le_max_right _ _),
            (looseStoredCode_workWithin codeDoorsTwo
              (rewardHitProbe codeDoorsKernelIface) 0 b hb2).mono (by
                dsimp only; rw [hAct2]; exact Nat.le_max_right _ _)⟩
        refine ⟨(looseCode.toCostedPolyAgent (rewardHitProbe codeDoorsKernelIface)).toKernel.agent,
          storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hLooseWithin,
          fun bounded hFit => ?_⟩
        have hScore := looseStoredCode_classStreamSum codeDoorsTwo
          (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
          rewardHitProbe_quiet rewardHitProbe_hit b hb2
        have hLt := hit_memoryWithin_classStreamSum_lt codeDoorsQuietPercept
          codeDoorsHitPercept
          (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
          rewardHitProbe_quiet rewardHitProbe_hit
          (campaignWidth bits) (campaignSlots bits) bits (by omega) hSmall
          bounded hFit.memoryWithin
        exact hLt.trans_eq hScore.symm }
  neverFinished :=
    { beforeHorizon := by
        have hWGe14 : 14 ≤ campaignWidth budget.mutableBits :=
          campaignWidth_ge_fourteen budget.mutableBits hLe.1
        have hWGe14' : 14 ≤ 2 ^ campaignLogParam budget.mutableBits - 2 := hWGe14
        have h1 : campaignCutoff budget.mutableBits <
            2 * 15 * (campaignWidth budget.mutableBits + 1) := by
          unfold campaignCutoff; omega
        have hMul : 2 * 15 * (campaignWidth budget.mutableBits + 1) ≤
            campaignHorizon budget.mutableBits := by
          unfold campaignHorizon campaignSlots
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
        exact lt_of_lt_of_le h1 hMul
      continuing := by
        let bits := budget.mutableBits
        have hBits : 12 ≤ bits := hLe.1
        have hCode : 80 ≤ budget.staticBits := hLe.2.1
        have hWork : 10 ≤ budget.workPerStep := hLe.2.2
        have hWGe14 : 14 ≤ campaignWidth bits := campaignWidth_ge_fourteen bits hBits
        have hWEven : campaignWidth bits % 2 = 0 := campaignWidth_even bits hBits
        have hAct2 : (PolyInterface.ofFixed codeDoorsKernelIface).maxActions.word.toNat = 2 := rfl
        let parityCode := parityStoredLearnerCode
          (iface := PolyInterface.ofFixed codeDoorsKernelIface) codeDoorsTwo (0 : Fin 1)
        have hParityWithin : StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
            ⟨budget.mutableBits, budget.staticBits, budget.workPerStep⟩ parityCode :=
          ⟨by change 1 ≤ budget.mutableBits; omega,
            (parityStoredLearnerCode_codeBits_le codeDoorsTwo 0).trans (by
              unfold parityStoredLearnerCodeBitsBound; omega),
            (parityStoredLearnerCode_workWithin codeDoorsTwo
              (rewardHitProbe codeDoorsKernelIface) 0).mono (by dsimp only; rw [hAct2]; omega)⟩
        refine ⟨(parityCode.toCostedPolyAgent (rewardHitProbe codeDoorsKernelIface)).toKernel.agent,
          storedCircuitKernelClass_withinResourceBudget_of_storedCodeWithin hParityWithin,
          fun rival _ hFroz => ?_⟩
        have hRival := hit_freezesWithRecentWindow_from_slot1_le codeDoorsQuietPercept
          codeDoorsHitPercept
          (fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0)
          rewardHitProbe_quiet rewardHitProbe_hit
          (campaignWidth bits) (campaignSlots bits) (campaignWindowWidth bits)
          (by omega) (by unfold campaignSlots campaignWidth at *; omega) le_rfl rival
          ((FreezesOnClass.freezesWithRecentWindow_zero hFroz).mono_window (Nat.zero_le _))
        have hLearner := parityStoredLearner_classStreamSum_from_slot1_gt_window codeDoorsTwo
          (rewardHitProbe codeDoorsKernelIface) 0 codeDoorsQuietPercept codeDoorsHitPercept
          rewardHitProbe_quiet rewardHitProbe_hit (campaignWidth bits) (campaignSlots bits)
          (by omega) rfl hWEven
        exact lt_of_le_of_lt hRival hLearner }

noncomputable def hitCodeDoors_storedCircuit_bigScalingFamily :
    BigScalingFamily codeDoorsKernelIface
      (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass
      ⟨12, 80, 10⟩ defaultShareDenom 1 where
  positive := by decide
  looseBudget := fun budget =>
    let b := campaignLogParam budget.mutableBits
    ⟨max budget.mutableBits (cBits b + (2 ^ b - 1)),
      max budget.staticBits (looseCodeBitsBound b 0),
      max budget.workPerStep (2 + 13 * b + 24)⟩
  length := fun budget => campaignWidth budget.mutableBits
  slots := fun budget => campaignSlots budget.mutableBits
  cutoff := fun budget => campaignCutoff budget.mutableBits
  horizon := fun budget => campaignHorizon budget.mutableBits
  campaignAt := hitCodeDoors_stationaryBigCampaignAt
  vanishing := fun q => ⟨q, fun budget _ hGe => by
    dsimp only [hitCodeDoors_stationaryBigCampaignAt, hitCodeDoors_concealed10]
    refine ⟨by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.pow_pos (by decide), ?_⟩
    rw [Nat.mul_one, Finset.card_univ, Fintype.card_fin]
    have hLt : q < 2 ^ q := Nat.lt_two_pow_self
    have hS : budget.mutableBits + 1 ≤ campaignWidth budget.mutableBits :=
      bits_add_one_le_campaignSlots budget.mutableBits
    have hPow : 2 ^ q ≤ 2 ^ campaignWidth budget.mutableBits :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega⟩

theorem hitCodeDoors_threeAxis_campaign_and_loophole_refutation
    (bits : Nat) (hBits : 12 ≤ bits) :
    let b := campaignLogParam bits
    let hb2 : 2 ≤ b := (by have := campaignLogParam_ge_four bits hBits; omega)
    let w := campaignWidth bits
    let fam := hitCodeDoors codeDoorsQuietPercept codeDoorsHitPercept w
    let isHit : Features.Percept codeDoorsKernelIface → Bool :=
      fun p => rewardHitProbe codeDoorsKernelIface (PolyPercept.ofFixed p) 0
    let loopholeCode := windowLoopholeStoredCode
      (iface := PolyInterface.ofFixed codeDoorsKernelIface) codeDoorsTwo (0 : Fin 1) b hb2
    let loopholeAgent := (loopholeCode.toCostedPolyAgent
      (rewardHitProbe codeDoorsKernelIface)).toKernel.agent
    let learnerCode := parityStoredLearnerCode
      (iface := PolyInterface.ofFixed codeDoorsKernelIface) codeDoorsTwo (0 : Fin 1)
    let learnerAgent := (learnerCode.toCostedPolyAgent
      (rewardHitProbe codeDoorsKernelIface)).toKernel.agent
    let c := hitCodeDoors_storedThreeAxisBigCampaign bits hBits
    Nonempty (OpenStationaryBigCampaign codeDoorsKernelIface bits
      (cBits b + (2 ^ b - 1)) defaultShareDenom w (campaignSlots bits) 1
      (campaignCutoff bits) (campaignHorizon bits)) ∧
    Nonempty (StationaryBigCampaign codeDoorsKernelIface
      (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      ⟨cBits b + (2 ^ b - 1), campaignCodeBudget bits, campaignWorkBudget bits⟩
      defaultShareDenom w (campaignSlots bits) 1
      (campaignCutoff bits) (campaignHorizon bits)) ∧
    StoredResourceGap (rewardHitProbe codeDoorsKernelIface)
      (fun agent => classStreamSum
        (campaignClass c.family w (campaignSlots bits))
        c.assignments c.pay agent.toKernel 0 (campaignHorizon bits))
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      ⟨cBits b + (2 ^ b - 1), campaignCodeBudget bits, campaignWorkBudget bits⟩ ∧
    WindowNeverFinished (campaignClass c.family w (campaignSlots bits))
      (WithinResourceBudget (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass)
      (fun startStep agent => classStreamSum
        (campaignClass c.family w (campaignSlots bits))
        c.assignments c.pay agent startStep (campaignHorizon bits))
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      (campaignCutoff bits) (campaignHorizon bits) (campaignWindowWidth bits) ∧
    DeclaredPartitionNeverFinished
      (campaignClass c.family w (campaignSlots bits))
      (WithinResourceBudget (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass)
      (fun startStep agent => classStreamSum
        (campaignClass c.family w (campaignSlots bits))
        c.assignments c.pay agent startStep (campaignHorizon bits))
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      (campaignCutoff bits) (campaignHorizon bits) (campaignWindowWidth bits) ∧
    PerceptWindowNeverFinished (campaignClass c.family w (campaignSlots bits))
      (WithinResourceBudget (storedCircuitKernelClass codeDoorsKernelIface 1
        (rewardHitProbe codeDoorsKernelIface)).toParameterizedClass)
      (fun startStep agent => classStreamSum
        (campaignClass c.family w (campaignSlots bits))
        c.assignments c.pay agent startStep (campaignHorizon bits))
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩
      (campaignCutoff bits) (campaignHorizon bits) ∧
    (∃ target : ℚ, CapacityDependent
      (fun m => ∀ code : StoredCircuitCode (PolyInterface.ofFixed codeDoorsKernelIface) 1,
        StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
          ⟨m, campaignCodeBudget bits, campaignWorkBudget bits⟩ code →
        classStreamSum (campaignClass c.family w (campaignSlots bits))
          c.assignments c.pay (code.toCostedPolyAgent
            (rewardHitProbe codeDoorsKernelIface)).agent.toKernel 0 (campaignHorizon bits) <
          target)
      bits (cBits b + (2 ^ b - 1))) ∧
    (StoredCodeWithin (rewardHitProbe codeDoorsKernelIface)
      ⟨bits, campaignCodeBudget bits, campaignWorkBudget bits⟩ loopholeCode ∧
      (¬ FreezesOnClass (campaignClass fam w w) loopholeAgent (w + 1) ∧
        ¬ ExperienceFree loopholeAgent) ∧
      (∃ (f g : Fin (w + 1) → Fin (2 ^ w)) (tPost : Nat),
        w + 1 ≤ tPost ∧ tPost < 2 * (w + 1) * (w + 1) ∧
        (∀ t, t ≤ w + 1 →
          Kernel.loop (campaign fam w w f) loopholeAgent (campaignStart fam w w f) t =
            Kernel.loop (campaign fam w w g) loopholeAgent (campaignStart fam w w g) t) ∧
        Kernel.actionAt (campaign fam w w f) loopholeAgent (campaignStart fam w w f) tPost ≠
          Kernel.actionAt (campaign fam w w g) loopholeAgent (campaignStart fam w w g) tPost) ∧
      (FreezesWithRecentWindowOnClass (campaignClass fam w w) loopholeAgent (w + 1) 1 ∧
        DeclaredWindowFrozenOnClass (campaignClass fam w w) loopholeAgent (w + 1) 1 ∧
        PolyDeclaredWindowFrozenOnClass (PolyWorldClass.ofKernel (campaignClass fam w w))
          (loopholeCode.toCostedPolyAgent (rewardHitProbe codeDoorsKernelIface)).agent (w + 1) 1) ∧
      (∀ rival : Kernel.Agent codeDoorsKernelIface, ExperienceFree rival →
        classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) rival (w + 1)
            (campaignHorizon bits) <
          classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit)
            loopholeAgent (w + 1) (campaignHorizon bits)) ∧
      classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) loopholeAgent
          (w + 1) (campaignHorizon bits) <
        classStreamSum (campaignClass fam w w) (hitAllAssignments w w) (hitPay isHit) learnerAgent
          (w + 1) (campaignHorizon bits)) := by
  let c := hitCodeDoors_storedThreeAxisBigCampaign bits hBits
  exact ⟨⟨c.toOpenStationaryBigCampaign⟩, ⟨c.toStationaryBigCampaign⟩, c.storedGap,
    c.windowNeverFinished_stored, c.declaredPartitionNeverFinished_stored,
    c.perceptWindowNeverFinished_stored, c.storedGap.memoryDependent lt_irrefl,
    windowLoophole_refutes_allMemoryFreezing bits hBits⟩

end AcornVerif.PolyWorkMemoryCampaign
