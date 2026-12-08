module

public import AcornPrimitives.Demon
public import AcornPrimitives.Exploration
public import AcornPrimitives.Planning
public import AcornVerif.CurrentFeatureConsumers
public import AcornVerif.Resource.LearnerWork

@[expose] public section

namespace AcornVerif.Resource.Twin

open Acorn Acorn.Features

variable {config : Acorn.Config} {dimension : Dimension} {actions : Nat} {count : Word.Count}

def managedApply (κ : Costs) (learner : Managed config dimension) (entry : SwiftTd.Entry dimension)
    (permitted : SwiftTd.Permitted entry learner.phase) : Costed (Managed config dimension) :=
  ⟨learner.apply entry permitted,
    κ .managedEntry + entryBound κ dimension.capacity learner.state.transient.eligible.size entry⟩

theorem managedApply_costed (κ : Costs) (learner : Managed config dimension)
    (entry : SwiftTd.Entry dimension) (permitted : SwiftTd.Permitted entry learner.phase) :
    (learner.applyCosted entry permitted).Within κ
      (managedApply κ learner entry permitted).work :=
  learner.applyCosted_within κ entry permitted (applyCosted_within κ entry learner.state)

theorem managedApply_work (κ : Costs) (learner : Managed config dimension)
    (entry : SwiftTd.Entry dimension) (permitted : SwiftTd.Permitted entry learner.phase) :
    (managedApply κ learner entry permitted).work ≤
      κ .managedEntry + entryBound κ dimension.capacity dimension.capacity entry :=
  Nat.add_le_add_left
    (entryBound_mono κ _ (CurrentFeatureConsumers.managed_capacity learner) entry) _

abbrev creditBound (κ : Costs) (capacity : Nat) : Nat :=
  κ .managedEntry + firstLoopBound κ capacity +
    (κ .creditRestart + (κ .managedEntry + zeroBound κ capacity))

theorem creditCosted_within (κ : Costs) (learner : Managed config dimension)
    (delta vd decay : Binary32) (restart : Bool) :
    (learner.creditCosted delta vd decay restart).Within κ (creditBound κ dimension.capacity) :=
  learner.creditCosted_within κ delta vd decay restart
    ((managedApply_costed κ learner (.first delta vd decay) trivial).mono
      (managedApply_work κ learner (.first delta vd decay) trivial))
    (fun m => (managedApply_costed κ m .clear trivial).mono
      (managedApply_work κ m .clear trivial))

def credit (κ : Costs) (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) : Costed { result : Managed config dimension // result.phase = true } :=
  ⟨learner.credit delta vd decay restart, creditBound κ dimension.capacity⟩

theorem credit_work (κ : Costs) (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) :
    (credit κ learner delta vd decay restart).work ≤ creditBound κ dimension.capacity :=
  Nat.le_refl _

theorem credit_costed (κ : Costs) (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) :
    (learner.creditCosted delta vd decay restart).Within κ
      (credit κ learner delta vd decay restart).work :=
  creditCosted_within κ learner delta vd decay restart

abbrev predictAllBound (κ : Costs) (rows width : Nat) : Nat :=
  Library.vectorMap.work (κ .visit) rows (Library.foldl.work (κ .visit) width (κ .sumTerm))

theorem predictAllCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    (controller.predictAllCosted features).Within κ
      (predictAllBound κ actions features.indices.length) :=
  controller.predictAllCosted_within κ features

def predictAll (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) : Costed (Vector Binary32 actions) :=
  ⟨controller.predictAll features, predictAllBound κ actions features.indices.length⟩

theorem predictAll_val (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    (predictAll κ controller features).val = controller.predictAll features := rfl

theorem predictAll_work (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    (predictAll κ controller features).work ≤
      predictAllBound κ actions features.indices.length := Nat.le_refl _

theorem predictAll_costed (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    (controller.predictAllCosted features).Within κ (predictAll κ controller features).work :=
  predictAllCosted_within κ controller features

abbrev clearBound (κ : Costs) (rows capacity : Nat) : Nat :=
  Library.vectorMap.work (κ .visit) rows (κ .managedEntry + zeroBound κ capacity) +
    κ .controllerClose

theorem clearCosted_within (κ : Costs) (controller : Controller config dimension actions) :
    controller.clearCosted.Within κ (clearBound κ actions dimension.capacity) :=
  controller.clearCosted_within κ fun learner =>
    (managedApply_costed κ learner .clear trivial).mono
      (managedApply_work κ learner .clear trivial)

def clear (κ : Costs) (controller : Controller config dimension actions) :
    Costed (Controller config dimension actions) :=
  ⟨controller.clear, clearBound κ actions dimension.capacity⟩

theorem clear_val (κ : Costs) (controller : Controller config dimension actions) :
    (clear κ controller).val = controller.clear := rfl

theorem clear_work (κ : Costs) (controller : Controller config dimension actions) :
    (clear κ controller).work ≤ clearBound κ actions dimension.capacity := Nat.le_refl _

theorem clear_costed (κ : Costs) (controller : Controller config dimension actions) :
    controller.clearCosted.Within κ (clear κ controller).work := clearCosted_within κ controller

abbrev creditStepBound (κ : Costs) (rows capacity width : Nat) : Nat :=
  creditBound κ capacity + (secondLoopBound κ width +
    (Library.mapFinIdx.work (κ .visit) rows (creditBound κ capacity) + κ .creditClose))

theorem detachedUpdateCosted_within {α β : Type} {size : Nat} {items : Vector α size}
    {index : Fin size} {update : α → Acorn.Costed (α × β)} {κ : Costs} {bound : Nat}
    (fits : (update (items.get index)).Within κ bound) :
    (detachedUpdateCosted items index update).Within κ bound :=
  Acorn.Features.detachedUpdateCosted_within fits

theorem creditStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    (controller.creditStepCosted features action lag delta decay).Within κ
      (creditStepBound κ actions dimension.capacity features.indices.length) :=
  controller.creditStepCosted_within κ features action lag delta decay
    (fun learner => creditCosted_within κ learner delta controller.vDelta decay
      controller.restartPending)
    (fun state => learnSecondLoopCosted_within κ config state features .zero)

def creditStep (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) : Costed (Controller config dimension actions) :=
  ⟨controller.creditStep features action lag delta decay,
    creditStepBound κ actions dimension.capacity features.indices.length⟩

theorem creditStep_val (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    (creditStep κ controller features action lag delta decay).val =
      controller.creditStep features action lag delta decay := rfl

theorem creditStep_work (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    (creditStep κ controller features action lag delta decay).work ≤
      creditStepBound κ actions dimension.capacity features.indices.length := Nat.le_refl _

theorem creditStep_costed (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    (controller.creditStepCosted features action lag delta decay).Within κ
      (creditStep κ controller features action lag delta decay).work :=
  creditStepCosted_within κ controller features action lag delta decay

theorem valuesStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (controller.valuesStepCosted features values action reward bootstrap decay).Within κ
      (κ .valuesOpen + creditStepBound κ actions dimension.capacity features.indices.length) :=
  controller.valuesStepCosted_within κ features values action reward bootstrap decay
    (creditStepCosted_within κ controller features action _ _ decay)

def valuesStep (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    Costed (Controller config dimension actions) :=
  ⟨controller.valuesStep features values action reward bootstrap decay,
    κ .valuesOpen + creditStepBound κ actions dimension.capacity features.indices.length⟩

theorem valuesStep_val (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (valuesStep κ controller features values action reward bootstrap decay).val =
      controller.valuesStep features values action reward bootstrap decay := rfl

theorem valuesStep_work (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (valuesStep κ controller features values action reward bootstrap decay).work ≤
      κ .valuesOpen + creditStepBound κ actions dimension.capacity features.indices.length :=
  Nat.le_refl _

theorem valuesStep_costed (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (controller.valuesStepCosted features values action reward bootstrap decay).Within κ
      (valuesStep κ controller features values action reward bootstrap decay).work :=
  valuesStepCosted_within κ controller features values action reward bootstrap decay

abbrev releaseBound (κ : Costs) (capacity : Nat) : Nat :=
  Library.foldlArray.work (κ .visit) capacity (κ .clearRegisters) + κ .releaseClose

theorem releaseCosted_within (κ : Costs) (controller : Controller config dimension actions) :
    controller.releaseCosted.Within κ
      (Library.vectorMap.work (κ .visit) actions
        (κ .managedEntry + releaseBound κ dimension.capacity) + κ .controllerClose) :=
  controller.releaseCosted_within κ fun learner =>
    (managedApply_costed κ learner .release trivial).mono
      (managedApply_work κ learner .release trivial)

def release (κ : Costs) (controller : Controller config dimension actions) :
    Costed (Controller config dimension actions) :=
  ⟨controller.release, Library.vectorMap.work (κ .visit) actions
    (κ .managedEntry + releaseBound κ dimension.capacity) + κ .controllerClose⟩

theorem release_val (κ : Costs) (controller : Controller config dimension actions) :
    (release κ controller).val = controller.release := rfl

theorem release_work (κ : Costs) (controller : Controller config dimension actions) :
    (release κ controller).work ≤
      Library.vectorMap.work (κ .visit) actions
        (κ .managedEntry + releaseBound κ dimension.capacity) + κ .controllerClose :=
  Nat.le_refl _

theorem release_costed (κ : Costs) (controller : Controller config dimension actions) :
    controller.releaseCosted.Within κ (release κ controller).work :=
  releaseCosted_within κ controller

abbrev stopBound (κ : Costs) (rows capacity : Nat) : Nat :=
  Library.vectorMap.work (κ .visit) rows
    (creditBound κ capacity + (κ .managedEntry + releaseBound κ capacity)) + κ .controllerClose

theorem stopStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (delta : Binary32) :
    (controller.stopStepCosted delta).Within κ (stopBound κ actions dimension.capacity) :=
  controller.stopStepCosted_within κ delta
    (fun learner => creditCosted_within κ learner delta controller.vDelta .zero
      controller.restartPending)
    (fun learner => (managedApply_costed κ learner .release trivial).mono
      (managedApply_work κ learner .release trivial))

def stopStep (κ : Costs) (controller : Controller config dimension actions) (delta : Binary32) :
    Costed (Controller config dimension actions) :=
  ⟨controller.stopStep delta, stopBound κ actions dimension.capacity⟩

theorem stopStep_val (κ : Costs) (controller : Controller config dimension actions)
    (delta : Binary32) : (stopStep κ controller delta).val = controller.stopStep delta := rfl

theorem stopStep_work (κ : Costs) (controller : Controller config dimension actions)
    (delta : Binary32) :
    (stopStep κ controller delta).work ≤ stopBound κ actions dimension.capacity := Nat.le_refl _

theorem stopStep_costed (κ : Costs) (controller : Controller config dimension actions)
    (delta : Binary32) :
    (controller.stopStepCosted delta).Within κ (stopStep κ controller delta).work :=
  stopStepCosted_within κ controller delta

abbrev terminalCreditBound (κ : Costs) (rows capacity : Nat) : Nat :=
  κ .learnerError + (Library.vectorMap.work (κ .visit) rows
    (κ .managedEntry + firstLoopBound κ capacity) + clearBound κ rows capacity)

theorem terminalCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (reward : Binary32) :
    (controller.terminalCosted reward).Within κ
      (terminalCreditBound κ actions dimension.capacity) :=
  controller.terminalCosted_within κ reward
    (fun learner => (managedApply_costed κ learner _ trivial).mono
      (managedApply_work κ learner _ trivial))
    (fun c => clearCosted_within κ c)

def terminal (κ : Costs) (controller : Controller config dimension actions) (reward : Binary32) :
    Costed (Controller config dimension actions) :=
  ⟨controller.terminal reward, terminalCreditBound κ actions dimension.capacity⟩

theorem terminal_val (κ : Costs) (controller : Controller config dimension actions)
    (reward : Binary32) : (terminal κ controller reward).val = controller.terminal reward := rfl

theorem terminal_work (κ : Costs) (controller : Controller config dimension actions)
    (reward : Binary32) :
    (terminal κ controller reward).work ≤ terminalCreditBound κ actions dimension.capacity :=
  Nat.le_refl _

theorem terminal_costed (κ : Costs) (controller : Controller config dimension actions)
    (reward : Binary32) :
    (controller.terminalCosted reward).Within κ (terminal κ controller reward).work :=
  terminalCosted_within κ controller reward

theorem retireCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (feature : FeatIdx dimension) :
    (controller.retireCosted feature).Within κ
      (Library.vectorMap.work (κ .visit) actions (κ .managedEntry +
        (κ .retire + Library.findIdx.work (κ .visit) dimension.capacity (κ .compare))) +
        κ .controllerClose) :=
  controller.retireCosted_within κ feature fun learner =>
    (managedApply_costed κ learner (.retire feature) trivial).mono
      (managedApply_work κ learner (.retire feature) trivial)

def retire (κ : Costs) (controller : Controller config dimension actions)
    (feature : FeatIdx dimension) : Costed (Controller config dimension actions) :=
  ⟨controller.retire feature,
    Library.vectorMap.work (κ .visit) actions (κ .managedEntry +
      (κ .retire + Library.findIdx.work (κ .visit) dimension.capacity (κ .compare))) +
      κ .controllerClose⟩

theorem retire_val (κ : Costs) (controller : Controller config dimension actions)
    (feature : FeatIdx dimension) :
    (retire κ controller feature).val = controller.retire feature := rfl

theorem retire_work (κ : Costs) (controller : Controller config dimension actions)
    (feature : FeatIdx dimension) :
    (retire κ controller feature).work ≤
      Library.vectorMap.work (κ .visit) actions (κ .managedEntry +
        (κ .retire + Library.findIdx.work (κ .visit) dimension.capacity (κ .compare))) +
        κ .controllerClose := Nat.le_refl _

theorem retire_costed (κ : Costs) (controller : Controller config dimension actions)
    (feature : FeatIdx dimension) :
    (controller.retireCosted feature).Within κ (retire κ controller feature).work :=
  retireCosted_within κ controller feature

theorem planCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (action : Action actions) (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    (controller.planCosted action features target).Within κ
      (planBound κ features.indices.length + κ .planClose) :=
  controller.planCosted_within κ action features target
    (planStepCosted_within κ config _ features target)

def plan (κ : Costs) (controller : Controller config dimension actions) (action : Action actions)
    (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    Costed (Controller config dimension actions × Binary32) :=
  ⟨controller.plan action features target, planBound κ features.indices.length + κ .planClose⟩

theorem plan_val (κ : Costs) (controller : Controller config dimension actions)
    (action : Action actions) (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    (plan κ controller action features target).val = controller.plan action features target := rfl

theorem plan_work (κ : Costs) (controller : Controller config dimension actions)
    (action : Action actions) (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    (plan κ controller action features target).work ≤
      planBound κ features.indices.length + κ .planClose := Nat.le_refl _

theorem plan_costed (κ : Costs) (controller : Controller config dimension actions)
    (action : Action actions) (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    (controller.planCosted action features target).Within κ
      (plan κ controller action features target).work :=
  planCosted_within κ controller action features target

abbrev bestBound (κ : Costs) (size : Nat) : Nat :=
  κ .read + (Library.toList.control (κ .visit) size +
    (Library.drop.control (κ .visit) 1 + Library.foldl.work (κ .visit) size (κ .compare)))

theorem bestCosted_within (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.bestCosted.Within κ (bestBound κ count.word.toNat) :=
  snapshot.bestCosted_within κ

abbrev candidatesBound (κ : Costs) (size : Nat) : Nat :=
  bestBound κ size + (κ .tieThreshold + (Library.finRange.control (κ .visit) size +
    Library.filter.work (κ .visit) size (κ .candidate)))

theorem candidatesCosted_within (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.candidatesCosted.Within κ (candidatesBound κ count.word.toNat) :=
  snapshot.candidatesCosted_within κ (bestCosted_within κ snapshot)

theorem candidates_length (snapshot : PolicySnapshot count) :
    snapshot.candidates.length ≤ count.word.toNat :=
  snapshot.candidates_length

theorem reservoirCosted_within (κ : Costs) (pending : List (Action actions)) (seen : UInt64)
    (pick : Action actions) (rng : Rng.Xoshiro256) :
    (reservoirCosted pending seen pick rng).Within κ
      (pass (κ .visit) pending.length (κ .reservoirDraw)) :=
  Acorn.Features.reservoirCosted_within κ pending seen pick rng

abbrev greedyBound (κ : Costs) (size : Nat) : Nat :=
  candidatesBound κ size + (pass (κ .visit) size (κ .reservoirDraw) + κ .visit +
    Library.length.control (κ .visit) size + Library.range.control (κ .visit) size)

theorem greedyCosted_within (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.greedyCosted rng).Within κ (greedyBound κ count.word.toNat) :=
  snapshot.greedyCosted_within κ rng (candidatesCosted_within κ snapshot)

abbrev probabilitiesBound (κ : Costs) (size : Nat) : Nat :=
  candidatesBound κ size + Library.length.control (κ .visit) size + bestBound κ size +
    κ .probabilitiesOpen +
    Library.vectorMap.work (κ .visit) size (κ .probability)

theorem probabilitiesCosted_within (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.probabilitiesCosted.Within κ (probabilitiesBound κ count.word.toNat) :=
  snapshot.probabilitiesCosted_within κ (candidatesCosted_within κ snapshot)
    (bestCosted_within κ snapshot)

abbrev consistentBound (κ : Costs) (size : Nat) : Nat :=
  probabilitiesBound κ size + Library.vectorEq.control (κ .visit + κ .compare) size

theorem consistentCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (behaviour : Vector Binary32 count.word.toNat) :
    (snapshot.consistentCosted behaviour).Within κ (consistentBound κ count.word.toNat) :=
  snapshot.consistentCosted_within κ behaviour (probabilitiesCosted_within κ snapshot)

theorem drawCosted_within (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.drawCosted rng).Within κ
      (κ .drawClose + max (κ .uniform) (greedyBound κ count.word.toNat)) :=
  PolicySnapshot.drawCosted_within κ snapshot rng (greedyCosted_within κ snapshot)

abbrev persistentBound (κ : Costs) (size : Nat) : Nat :=
  κ .explorationBegin + (greedyBound κ size + probabilitiesBound κ size)

theorem drawPersistentCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (rng : Rng.Xoshiro256) :
    (snapshot.drawPersistentCosted rng).Within κ (persistentBound κ count.word.toNat) :=
  snapshot.drawPersistentCosted_within κ rng (greedyCosted_within κ snapshot)
    (probabilitiesCosted_within κ snapshot)

def best (κ : Costs) (snapshot : PolicySnapshot count) : Costed Binary32 :=
  ⟨snapshot.best, bestBound κ count.word.toNat⟩

theorem best_val (κ : Costs) (snapshot : PolicySnapshot count) :
    (best κ snapshot).val = snapshot.best := rfl

theorem best_work (κ : Costs) (snapshot : PolicySnapshot count) :
    (best κ snapshot).work ≤ bestBound κ count.word.toNat := Nat.le_refl _

theorem best_costed (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.bestCosted.Within κ (best κ snapshot).work := bestCosted_within κ snapshot

def candidates (κ : Costs) (snapshot : PolicySnapshot count) :
    Costed (List (Action count.word.toNat)) :=
  ⟨snapshot.candidates, candidatesBound κ count.word.toNat⟩

theorem candidates_val (κ : Costs) (snapshot : PolicySnapshot count) :
    (candidates κ snapshot).val = snapshot.candidates := rfl

theorem candidates_work (κ : Costs) (snapshot : PolicySnapshot count) :
    (candidates κ snapshot).work ≤ candidatesBound κ count.word.toNat := Nat.le_refl _

theorem candidates_costed (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.candidatesCosted.Within κ (candidates κ snapshot).work :=
  candidatesCosted_within κ snapshot

def greedy (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Costed (Action count.word.toNat × Rng.Xoshiro256) :=
  ⟨snapshot.greedy rng, greedyBound κ count.word.toNat⟩

theorem greedy_val (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (greedy κ snapshot rng).val = snapshot.greedy rng := rfl

theorem greedy_work (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (greedy κ snapshot rng).work ≤ greedyBound κ count.word.toNat := Nat.le_refl _

theorem greedy_costed (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.greedyCosted rng).Within κ (greedy κ snapshot rng).work :=
  greedyCosted_within κ snapshot rng

def probabilities (κ : Costs) (snapshot : PolicySnapshot count) :
    Costed (Vector Binary32 count.word.toNat) :=
  ⟨snapshot.probabilities, probabilitiesBound κ count.word.toNat⟩

theorem probabilities_val (κ : Costs) (snapshot : PolicySnapshot count) :
    (probabilities κ snapshot).val = snapshot.probabilities := rfl

theorem probabilities_work (κ : Costs) (snapshot : PolicySnapshot count) :
    (probabilities κ snapshot).work ≤ probabilitiesBound κ count.word.toNat := Nat.le_refl _

theorem probabilities_costed (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.probabilitiesCosted.Within κ (probabilities κ snapshot).work :=
  probabilitiesCosted_within κ snapshot

def draw (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Costed (PolicyDecision count × Rng.Xoshiro256) :=
  ⟨snapshot.draw rng, κ .drawClose + max (κ .uniform) (greedyBound κ count.word.toNat)⟩

theorem draw_work (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (draw κ snapshot rng).work ≤
      κ .drawClose + max (κ .uniform) (greedyBound κ count.word.toNat) := Nat.le_refl _

theorem draw_costed (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (snapshot.drawCosted rng).Within κ (draw κ snapshot rng).work :=
  drawCosted_within κ snapshot rng

def drawPersistent (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    Costed (PersistentDecision count × Rng.Xoshiro256) :=
  ⟨snapshot.drawPersistent rng, persistentBound κ count.word.toNat⟩

theorem drawPersistent_val (κ : Costs) (snapshot : PolicySnapshot count) (rng : Rng.Xoshiro256) :
    (drawPersistent κ snapshot rng).val = snapshot.drawPersistent rng := rfl

theorem drawPersistent_work (κ : Costs) (snapshot : PolicySnapshot count)
    (rng : Rng.Xoshiro256) :
    (drawPersistent κ snapshot rng).work ≤ persistentBound κ count.word.toNat := Nat.le_refl _

theorem drawPersistent_costed (κ : Costs) (snapshot : PolicySnapshot count)
    (rng : Rng.Xoshiro256) :
    (snapshot.drawPersistentCosted rng).Within κ (drawPersistent κ snapshot rng).work :=
  drawPersistentCosted_within κ snapshot rng

theorem snapshotCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    (controller.snapshotCosted features epsilon).Within κ
      (predictAllBound κ count.word.toNat features.indices.length + κ .snapshot) :=
  controller.snapshotCosted_within κ features epsilon
    (predictAllCosted_within κ controller features)

def snapshot (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    Costed (PolicySnapshot count) :=
  ⟨controller.snapshot features epsilon,
    predictAllBound κ count.word.toNat features.indices.length + κ .snapshot⟩

theorem snapshot_val (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    (snapshot κ controller features epsilon).val = controller.snapshot features epsilon := rfl

theorem snapshot_work (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    (snapshot κ controller features epsilon).work ≤
      predictAllBound κ count.word.toNat features.indices.length + κ .snapshot := Nat.le_refl _

theorem snapshot_costed (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    (controller.snapshotCosted features epsilon).Within κ
      (snapshot κ controller features epsilon).work :=
  snapshotCosted_within κ controller features epsilon

abbrev policyStepBound (κ : Costs) (rows capacity width : Nat) : Nat :=
  κ .policyOpen + (κ .valuesOpen + creditStepBound κ rows capacity width)

theorem policyStepCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    (controller.policyStepCosted features decision reward duration).Within κ
      (policyStepBound κ count.word.toNat dimension.capacity features.indices.length) :=
  controller.policyStepCosted_within κ features decision reward duration
    (valuesStepCosted_within κ controller features _ _ reward _ _)

def policyStep (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    Costed (Controller config dimension count.word.toNat) :=
  ⟨controller.policyStep features decision reward duration,
    policyStepBound κ count.word.toNat dimension.capacity features.indices.length⟩

theorem policyStep_val (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    (policyStep κ controller features decision reward duration).val =
      controller.policyStep features decision reward duration := rfl

theorem policyStep_work (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    (policyStep κ controller features decision reward duration).work ≤
      policyStepBound κ count.word.toNat dimension.capacity features.indices.length :=
  Nat.le_refl _

theorem policyStep_costed (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision count)
    (reward : Binary32) (duration : UInt32) :
    (controller.policyStepCosted features decision reward duration).Within κ
      (policyStep κ controller features decision reward duration).work :=
  policyStepCosted_within κ controller features decision reward duration

theorem persistentStepCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    (controller.persistentStepCosted features snapshot drawn reward duration).Within κ
      (policyStepBound κ count.word.toNat dimension.capacity features.indices.length) :=
  controller.persistentStepCosted_within κ features snapshot drawn reward duration
    (valuesStepCosted_within κ controller features _ _ reward _ _)

def persistentStep (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    Costed (Controller config dimension count.word.toNat) :=
  ⟨controller.persistentStep features snapshot drawn reward duration,
    policyStepBound κ count.word.toNat dimension.capacity features.indices.length⟩

theorem persistentStep_val (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    (persistentStep κ controller features snapshot drawn reward duration).val =
      controller.persistentStep features snapshot drawn reward duration := rfl

theorem persistentStep_work (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    (persistentStep κ controller features snapshot drawn reward duration).work ≤
      policyStepBound κ count.word.toNat dimension.capacity features.indices.length :=
  Nat.le_refl _

theorem persistentStep_costed (κ : Costs)
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    (controller.persistentStepCosted features snapshot drawn reward duration).Within κ
      (persistentStep κ controller features snapshot drawn reward duration).work :=
  persistentStepCosted_within κ controller features snapshot drawn reward duration

abbrev normalizedBound (κ : Costs) (size : Nat) : Nat :=
  Library.toList.control (κ .visit) size +
    (Library.map.work (κ .visit) size (κ .normalizedTerm)) +
    Library.foldl.work (κ .visit) size (κ .sumTerm) + κ .normalizedOpen

theorem normalizedStepSizeSumCosted_within (κ : Costs) (state : NumericState config dimension) :
    state.normalizedStepSizeSumCosted.Within κ
      (normalizedBound κ state.transient.eligible.size) :=
  state.normalizedStepSizeSumCosted_within κ

def normalizedStepSizeSum (κ : Costs) (state : NumericState config dimension) :
    Costed (Binary32 × Nat) :=
  ⟨state.normalizedStepSizeSum, normalizedBound κ state.transient.eligible.size⟩

theorem normalizedStepSizeSum_val (κ : Costs) (state : NumericState config dimension) :
    (normalizedStepSizeSum κ state).val = state.normalizedStepSizeSum := rfl

theorem normalizedStepSizeSum_work (κ : Costs) (state : NumericState config dimension) :
    (normalizedStepSizeSum κ state).work ≤ normalizedBound κ state.transient.eligible.size :=
  Nat.le_refl _

theorem normalizedStepSizeSum_costed (κ : Costs) (state : NumericState config dimension) :
    state.normalizedStepSizeSumCosted.Within κ (normalizedStepSizeSum κ state).work :=
  normalizedStepSizeSumCosted_within κ state

abbrev rateBound (κ : Costs) (rows capacity : Nat) : Nat :=
  Library.toList.control (κ .visit) rows +
    Library.foldl.work (κ .visit) rows (normalizedBound κ capacity + κ .rateTerm) + κ .rateClose

theorem normalizedBound_mono (κ : Costs) {size limit : Nat} (fits : size ≤ limit) :
    normalizedBound κ size ≤ normalizedBound κ limit := by
  have := Library.toList.control_mono (visit := κ .visit) fits
  have := Library.map.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .normalizedTerm))
  have := Library.foldl.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .sumTerm))
  simp only [normalizedBound]
  omega

theorem exploreRateCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat) :
    controller.exploreRateCosted.Within κ (rateBound κ count.word.toNat dimension.capacity) :=
  controller.exploreRateCosted_within κ fun learner =>
    (normalizedStepSizeSumCosted_within κ learner.state).mono
      (normalizedBound_mono κ (CurrentFeatureConsumers.managed_capacity learner))

def exploreRate (κ : Costs) (controller : Controller config dimension count.word.toNat) :
    Costed SwiftTd.ExploreRate :=
  ⟨controller.exploreRate, rateBound κ count.word.toNat dimension.capacity⟩

theorem exploreRate_val (κ : Costs) (controller : Controller config dimension count.word.toNat) :
    (exploreRate κ controller).val = controller.exploreRate := rfl

theorem exploreRate_work (κ : Costs) (controller : Controller config dimension count.word.toNat) :
    (exploreRate κ controller).work ≤ rateBound κ count.word.toNat dimension.capacity :=
  Nat.le_refl _

theorem exploreRate_costed (κ : Costs) (controller : Controller config dimension count.word.toNat) :
    controller.exploreRateCosted.Within κ (exploreRate κ controller).work :=
  exploreRateCosted_within κ controller

abbrev expectedBound (κ : Costs) (size : Nat) : Nat :=
  κ .read + (Library.toList.control (κ .visit) size +
    (Library.foldl.work (κ .visit) size (κ .compare) + (bestBound κ size + (κ .tieThreshold +
      (Library.foldl.work (κ .visit) size (κ .expectedTerm) + κ .expectedClose)))))

theorem expectedCosted_within (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.expectedCosted.Within κ (expectedBound κ count.word.toNat) :=
  snapshot.expectedCosted_within κ (bestCosted_within κ snapshot)

def expected (κ : Costs) (snapshot : PolicySnapshot count) : Costed Binary32 :=
  ⟨snapshot.expected, expectedBound κ count.word.toNat⟩

theorem expected_val (κ : Costs) (snapshot : PolicySnapshot count) :
    (expected κ snapshot).val = snapshot.expected := rfl

theorem expected_work (κ : Costs) (snapshot : PolicySnapshot count) :
    (expected κ snapshot).work ≤ expectedBound κ count.word.toNat := Nat.le_refl _

theorem expected_costed (κ : Costs) (snapshot : PolicySnapshot count) :
    snapshot.expectedCosted.Within κ (expected κ snapshot).work := expectedCosted_within κ snapshot

theorem servedProbabilitiesCosted_within (κ : Costs) (action : Action count.word.toNat) :
    (Features.servedProbabilitiesCosted action).Within κ
      (Library.ofFn.work (κ .visit) count.word.toNat (κ .read)) :=
  Features.servedProbabilitiesCosted_within κ action

def servedProbabilities (κ : Costs) (action : Action count.word.toNat) :
    Costed (Vector Binary32 count.word.toNat) :=
  ⟨Features.servedProbabilities action, Library.ofFn.work (κ .visit) count.word.toNat (κ .read)⟩

theorem servedProbabilities_val (κ : Costs) (action : Action count.word.toNat) :
    (servedProbabilities κ action).val = Features.servedProbabilities action := rfl

theorem servedProbabilities_work (κ : Costs) (action : Action count.word.toNat) :
    (servedProbabilities κ action).work ≤ Library.ofFn.work (κ .visit) count.word.toNat (κ .read) :=
  Nat.le_refl _

theorem servedProbabilities_costed (κ : Costs) (action : Action count.word.toNat) :
    (Features.servedProbabilitiesCosted action).Within κ (servedProbabilities κ action).work :=
  servedProbabilitiesCosted_within κ action

abbrev startStepBound (κ : Costs) (rows capacity width : Nat) : Nat :=
  (Library.vectorMap.work (κ .visit) rows (κ .managedEntry + releaseBound κ capacity) +
    κ .controllerClose) + creditStepBound κ rows capacity width

theorem startStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    (controller.startStepCosted features action lag).Within κ
      (startStepBound κ actions dimension.capacity features.indices.length) :=
  controller.startStepCosted_within κ features action lag (releaseCosted_within κ controller)
    (fun c => creditStepCosted_within κ c features action lag .zero .zero)

abbrev controllerStepBound (κ : Costs) (rows capacity width : Nat) : Nat :=
  predictAllBound κ rows width + ((κ .valuesOpen + creditStepBound κ rows capacity width) + 0)

theorem controllerStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (action : Action actions) (reward : Binary32) :
    (controller.stepCosted features action reward).Within κ
      (controllerStepBound κ actions dimension.capacity features.indices.length) :=
  controller.stepCosted_within κ features action reward
    (predictAllCosted_within κ controller features)
    (fun vals => valuesStepCosted_within κ controller features vals action reward _ _)

abbrev smdpStepBound (κ : Costs) (rows capacity width : Nat) : Nat :=
  predictAllBound κ rows width + (policyStepBound κ rows capacity width + 0)

theorem smdpStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32)
    (duration : UInt32) :
    (controller.smdpStepCosted features action reward duration).Within κ
      (smdpStepBound κ actions dimension.capacity features.indices.length) :=
  controller.smdpStepCosted_within κ features action reward duration
    (predictAllCosted_within κ controller features)
    (fun vals => valuesStepCosted_within κ controller features vals action reward _ _)

theorem closeStepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (reward continuation : Binary32) (duration : UInt32) :
    (controller.closeStepCosted reward continuation duration).Within κ
      (κ .policyOpen + (κ .learnerError + stopBound κ actions dimension.capacity)) :=
  controller.closeStepCosted_within κ reward continuation duration
    (fun d => stopStepCosted_within κ controller d)

abbrev backupErrorBound (κ : Costs) (size : Nat) : Nat :=
  expectedBound κ size + κ .learnerError

theorem backupErrorCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) :
    (controller.backupErrorCosted snapshot reward).Within κ
      (backupErrorBound κ count.word.toNat) :=
  controller.backupErrorCosted_within κ snapshot reward (expectedCosted_within κ snapshot)

def backupError (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (snapshot : PolicySnapshot count) (reward : Binary32) : Costed Binary32 :=
  ⟨controller.backupError snapshot reward, backupErrorBound κ count.word.toNat⟩

theorem backupError_val (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (snapshot : PolicySnapshot count) (reward : Binary32) :
    (backupError κ controller snapshot reward).val = controller.backupError snapshot reward :=
  rfl

theorem backupError_work (κ : Costs) (controller : Controller config dimension count.word.toNat)
    (snapshot : PolicySnapshot count) (reward : Binary32) :
    (backupError κ controller snapshot reward).work ≤ backupErrorBound κ count.word.toNat :=
  Nat.le_refl _

theorem backupError_costed (κ : Costs)
    (controller : Controller config dimension count.word.toNat) (snapshot : PolicySnapshot count)
    (reward : Binary32) :
    (controller.backupErrorCosted snapshot reward).Within κ
      (backupError κ controller snapshot reward).work :=
  backupErrorCosted_within κ controller snapshot reward

abbrev massBound (κ : Costs) (size : Nat) : Nat :=
  probabilitiesBound κ size + κ .probability

theorem massCosted_within (κ : Costs) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) :
    (snapshot.massCosted action).Within κ (massBound κ count.word.toNat) :=
  snapshot.massCosted_within κ action (probabilitiesCosted_within κ snapshot)

abbrev backupStepBound (κ : Costs) (size rows capacity width : Nat) : Nat :=
  backupErrorBound κ size + (massBound κ size + creditStepBound κ rows capacity width)

theorem backupStepCosted_within (κ : Costs)
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (action : Action count.word.toNat) (reward : Binary32) :
    (controller.backupStepCosted features snapshot action reward).Within κ
      (backupStepBound κ count.word.toNat count.word.toNat dimension.capacity
        features.indices.length) :=
  controller.backupStepCosted_within κ features snapshot action reward
    (backupErrorCosted_within κ controller snapshot reward)
    (massCosted_within κ snapshot action)
    (fun d dec => creditStepCosted_within κ controller features action _ d dec)

abbrev demonBound (κ : Costs) (capacity width limit : Nat) : Nat :=
  stepBound κ capacity width + κ .demonOutput +
    2 * (κ .read + Library.vectorAppend.control (κ .visit) limit) + κ .demonClose

theorem demonBankStepCosted_within_at (κ : Costs) {discounts : List Discount} {limit : Nat}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) (fits : discounts.length ≤ limit) :
    (bank.stepCosted features rewards).Within κ
      (pass (κ .visit) discounts.length
        (demonBound κ dimension.capacity features.indices.length limit)) :=
  bank.stepCosted_within κ features rewards fits fun _ learner reward =>
    (stepCosted_within κ _ learner.state features reward).mono <| by
      have first := Nat.mul_le_mul_right (firstVisit κ)
        (CurrentFeatureConsumers.managed_capacity learner)
      simp only [stepBound, firstLoopBound, NumericState.eligibleCount] at first ⊢
      omega

theorem demonBankStepCosted_within (κ : Costs) {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) :
    (bank.stepCosted features rewards).Within κ
      (pass (κ .visit) discounts.length
        (demonBound κ dimension.capacity features.indices.length discounts.length)) :=
  demonBankStepCosted_within_at κ bank features rewards (Nat.le_refl _)

theorem demonBound_mono (κ : Costs) (capacity limit : Nat) {width most : Nat}
    (fits : width ≤ most) :
    demonBound κ capacity width limit ≤ demonBound κ capacity most limit := by
  have read := Library.map.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .read))
  have sum := Library.foldl.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .sumTerm))
  have second := pass_mono (visit := κ .visit) fits (Nat.le_refl (κ .secondElement))
  simp only [demonBound, stepBound, secondLoopBound]
  omega

theorem demonBankStepCosted_within_capacity (κ : Costs) {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) :
    (bank.stepCosted features rewards).Within κ
      (pass (κ .visit) discounts.length
        (demonBound κ dimension.capacity dimension.capacity discounts.length)) :=
  (demonBankStepCosted_within κ bank features rewards).mono
    (pass_mono (Nat.le_refl _)
      (demonBound_mono κ _ _ (CurrentLearner.active_cardinality features)))

end AcornVerif.Resource.Twin
