module

public import AcornVerif.Resource.EncodeWork
public import AcornVerif.Resource.SelectionWork

@[expose] public section

namespace AcornVerif.Resource.Twin

open Acorn Acorn.Features Acorn.Handcrafted

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def chooseRun (κ : Costs) (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (percept : Percept interface) : Costed Unit := do
  Costed.op (κ .choose) ()
  let prepared := state.advanceClock
  Costed.discard (frame κ prepared percept.frame)
  selectRun κ (firstPlanning order planning) prepared.control
    (prepared.frame percept.frame).active percept.frame.declared percept.reward
    percept.frame.achieved

def chooseSelected (κ : Costs) (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (selects : order ≠ .actThenLearn) (percept : Percept interface) :
    Costed (Chosen interface profile config criterion dimension planning) :=
  Costed.via (state.chooseSelected order selects percept) (chooseRun κ state order percept)

abbrev frameWidth (interface : Interface) (config : Features.Config) : Nat :=
  config.tilings.toNat * (interface.words + interface.layout.length) + config.units.count

private theorem al {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add h1 h2

private theorem ml {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul h1 h2

private theorem max_le' {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : max a c ≤ max b d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left b d), Nat.le_trans h2 (Nat.le_max_right b d)⟩

private theorem lc (row : Library) {v₁ v₂ c₁ c₂ : Nat} (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) :
    row.control v₁ c₁ ≤ row.control v₂ c₂ :=
  Nat.mul_le_mul_left _ (al (ml hc hv) hv)

private theorem lw (row : Library) {v₁ v₂ c₁ c₂ b₁ b₂ : Nat}
    (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) :
    row.work v₁ c₁ b₁ ≤ row.work v₂ c₂ b₂ :=
  al (ml hc hb) (lc row hv hc)

private theorem pm {v₁ v₂ c₁ c₂ b₁ b₂ : Nat} (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) :
    pass v₁ c₁ b₁ ≤ pass v₂ c₂ b₂ :=
  al (ml hc (al hv hb)) hv

private theorem r {a : Nat} : a ≤ a := Nat.le_refl a

private theorem w_inputBound_mono (κ : Costs) {w l : Nat} (fits : w ≤ l) :
    inputBound κ w ≤ inputBound κ l :=
  al r (al (lc .contains r fits) (lc .append r fits))

private theorem w_rowInputBound_mono (κ : Costs) {w l : Nat} (fits : w ≤ l) :
    rowInputBound κ w ≤ rowInputBound κ l :=
  al (lw .filterMap r fits r) (al r (al r (w_inputBound_mono κ fits)))

private theorem w_expectedAtBound_mono (κ : Costs) (positions : Nat) {w l : Nat} (fits : w ≤ l) :
    expectedAtBound κ positions w ≤ expectedAtBound κ positions l :=
  lw .vectorMap r r (al (lw .foldl r fits r) r)

private theorem w_outcomeValuesBound_mono (κ : Costs) (positions : Nat) {w l : Nat}
    (fits : w ≤ l) :
    outcomeValuesBound κ positions w ≤ outcomeValuesBound κ positions l :=
  have f1 : w + 1 ≤ l + 1 := al fits r
  al (al (al (w_rowInputBound_mono κ fits) (w_expectedAtBound_mono κ positions f1)) r)
    (lw .ofFn r r (al (lw .foldl r f1 r) r))

private theorem w_predictBound_mono (κ : Costs) (positions : Nat) {w l : Nat} (fits : w ≤ l) :
    predictBound κ positions w ≤ predictBound κ positions l :=
  have f1 : w + 1 ≤ l + 1 := al fits r
  al (al r (w_inputBound_mono κ fits))
    (al (al (ml r (lw .foldl r f1 r)) (al (w_outcomeValuesBound_mono κ positions fits) r)) r)

private theorem w_predictAllBound_mono (κ : Costs) (rows : Nat) {w l : Nat} (fits : w ≤ l) :
    predictAllBound κ rows w ≤ predictAllBound κ rows l :=
  lw .vectorMap r r (lw .foldl r fits r)

private theorem w_secondLoopBound_mono (κ : Costs) {w l : Nat} (fits : w ≤ l) :
    secondLoopBound κ w ≤ secondLoopBound κ l :=
  al (al (al (al (lw .map r fits r) (lw .foldl r fits r)) (lw .foldl r fits r)) r)
    (pm r fits r)

private theorem w_stepBound_mono (κ : Costs) (count : Nat) {w l : Nat} (fits : w ≤ l) :
    stepBound κ count w ≤ stepBound κ count l :=
  al (al (al (lw .foldl r fits r) r) (w_secondLoopBound_mono κ fits)) r

private theorem w_beginBound_mono (κ : Costs) (capacity : Nat) {w l : Nat} (fits : w ≤ l) :
    beginBound κ capacity w ≤ beginBound κ capacity l :=
  al (al (al r (lw .foldl r fits r)) (w_secondLoopBound_mono κ fits)) r

private theorem w_updateRowsBound_mono (κ : Costs) (positions : Nat) {r1 r2 d1 d2 : Nat}
    (hr : r1 ≤ r2) (hd : d1 ≤ d2) :
    updateRowsBound κ positions r1 d1 ≤ updateRowsBound κ positions r2 d2 :=
  al (lw .mapFinIdx r r hr) (al (lw .mapFinIdx r r hd) r)

private theorem w_modelStepBound_mono (κ : Costs) (capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    modelStepBound κ capacity positions w ≤ modelStepBound κ capacity positions l :=
  have f1 : w + 1 ≤ l + 1 := al fits r
  al (al r (w_inputBound_mono κ fits))
    (al (ml r (al r (w_stepBound_mono κ capacity f1)))
      (al (al (w_rowInputBound_mono κ fits)
        (al r (w_updateRowsBound_mono κ positions
          (al r (w_stepBound_mono κ positions f1)) (al r (w_stepBound_mono κ positions f1))))) r))

private theorem w_modelBeginBound_mono (κ : Costs) (capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    modelBeginBound κ capacity positions w ≤ modelBeginBound κ capacity positions l :=
  have f1 : w + 1 ≤ l + 1 := al fits r
  al (al r (w_inputBound_mono κ fits))
    (al (ml r (al r (w_beginBound_mono κ capacity f1)))
      (al (al (w_rowInputBound_mono κ fits)
        (al r (w_updateRowsBound_mono κ positions
          (al r (w_beginBound_mono κ positions f1)) (al r (w_beginBound_mono κ positions f1))))) r))

private theorem w_indicatorBound_mono (κ : Costs) (positions : Nat) {w l : Nat} (fits : w ≤ l) :
    indicatorBound κ w positions ≤ indicatorBound κ l positions :=
  al (al (lw .filterMap r fits r) r) (lw .foldl r fits r)

private theorem w_outcomeBound_mono (κ : Costs) (positions : Nat) {w l : Nat} (fits : w ≤ l) :
    outcomeBound κ positions w ≤ outcomeBound κ positions l :=
  al (w_indicatorBound_mono κ positions fits)
    (al (w_predictAllBound_mono κ metaCount.word.toNat fits) r)

private theorem w_modelTerminalWorkBound_mono (κ : Costs) (capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    modelTerminalWorkBound κ capacity positions w ≤
      modelTerminalWorkBound κ capacity positions l :=
  al (w_outcomeBound_mono κ positions fits) r

private theorem w_modelStopBound_mono (κ : Costs) (capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    modelStopBound κ capacity positions w ≤ modelStopBound κ capacity positions l :=
  al (w_outcomeBound_mono κ positions fits) r

private theorem w_policyStepBound_mono (κ : Costs) (rows capacity : Nat)
    {w l : Nat} (fits : w ≤ l) :
    policyStepBound κ rows capacity w ≤ policyStepBound κ rows capacity l :=
  al r (al r (al r (al (w_secondLoopBound_mono κ fits) r)))

private theorem w_optionStepBound_mono (κ : Costs) (rows capacity : Nat)
    {w l : Nat} (fits : w ≤ l) :
    optionStepBound κ rows capacity w ≤ optionStepBound κ rows capacity l :=
  al r (al r (w_policyStepBound_mono κ rows capacity fits))

private theorem w_stepOptionBound_mono (κ : Costs) (rows capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    stepOptionBound κ rows capacity positions w ≤ stepOptionBound κ rows capacity positions l :=
  al r (al (w_optionStepBound_mono κ rows capacity fits)
    (w_modelStepBound_mono κ capacity positions fits))

private theorem w_closeOptionBound_mono (κ : Costs) (rows capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    closeOptionBound κ rows capacity positions w ≤ closeOptionBound κ rows capacity positions l :=
  al r (al r (al r (w_modelTerminalWorkBound_mono κ capacity positions fits)))

private theorem w_frozenBound_mono (κ : Costs) (rows capacity : Nat) {w l : Nat} (fits : w ≤ l) :
    frozenBound κ rows capacity w ≤ frozenBound κ rows capacity l :=
  al r (al (w_predictAllBound_mono κ rows fits) r)

private theorem w_decideBound_mono (κ : Costs) (rows capacity : Nat) {w l : Nat} (fits : w ≤ l) :
    decideBound κ rows capacity w ≤ decideBound κ rows capacity l :=
  al (w_frozenBound_mono κ rows capacity fits) r

private theorem w_settleBound_mono (κ : Costs) (rows capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    settleBound κ rows capacity positions w ≤ settleBound κ rows capacity positions l :=
  al (w_decideBound_mono κ rows capacity fits)
    (al (al r (al r (w_modelStepBound_mono κ capacity positions fits)))
      (al r (al r (w_modelStopBound_mono κ capacity positions fits))))

private theorem w_potentialBound_mono (κ : Costs) {w l : Nat} (fits : w ≤ l) :
    potentialBound κ w ≤ potentialBound κ l :=
  al (al r (lc .contains r fits)) r

private theorem w_primitiveBound_mono (κ : Costs) (rows capacity : Nat)
    {w l : Nat} (fits : w ≤ l) :
    primitiveBound κ rows capacity w ≤ primitiveBound κ rows capacity l :=
  al r (al (al (w_predictAllBound_mono κ rows fits) r) r)

private theorem w_dispatchBound_mono (κ : Costs) (rows capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    dispatchBound κ rows capacity positions w ≤ dispatchBound κ rows capacity positions l :=
  al (al r (w_policyStepBound_mono κ metaCount.word.toNat capacity fits))
    (al r (al (w_primitiveBound_mono κ rows capacity fits)
      (al (w_potentialBound_mono κ fits) (al r (al r (al r
        (al (w_settleBound_mono κ rows capacity positions fits)
          (al (al (al r (al r (w_frozenBound_mono κ rows capacity fits)))
              (w_modelBeginBound_mono κ capacity positions fits))
            (w_stepOptionBound_mono κ rows capacity positions fits)))))))))

private theorem w_planBound_mono (κ : Costs) {w l : Nat} (fits : w ≤ l) :
    planBound κ w ≤ planBound κ l :=
  al (al (al (al (lw .foldl r fits r) (lw .map r fits r)) (lw .foldl r fits r)) (pm r fits r)) r

private theorem w_planFreeBound_mono (κ : Costs) (rows capacity positions : Nat)
    {w l : Nat} (fits : w ≤ l) :
    planFreeBound κ rows capacity positions w ≤ planFreeBound κ rows capacity positions l :=
  have look : lookAheadBound κ positions w ≤ lookAheadBound κ positions l :=
    al (w_predictBound_mono κ positions fits) (al (al (w_planBound_mono κ fits) r) r)
  al r (al r (al (al (lw .foldl r r (al look r)) r) r))

private theorem w_atBoundaryBound_mono (κ : Costs) (rows capacity positions units : Nat)
    {w l : Nat} (fits : w ≤ l) :
    atBoundaryBound κ rows capacity positions units w ≤
      atBoundaryBound κ rows capacity positions units l :=
  have drawM : drawMetaBound κ rows capacity w ≤ drawMetaBound κ rows capacity l :=
    al r (al (al (w_predictAllBound_mono κ metaCount.word.toNat fits) r) r)
  al r (al (w_planFreeBound_mono κ rows capacity positions fits)
    (al drawM (al r (al (w_closeOptionBound_mono κ rows capacity positions fits)
      (w_dispatchBound_mono κ rows capacity positions fits)))))

theorem selectBound_mono (κ : Costs) (rows capacity positions units : Nat)
    {width limit : Nat} (fits : width ≤ limit) :
    selectBound κ rows capacity positions units width ≤
      selectBound κ rows capacity positions units limit :=
  have prep : prepareBound κ rows capacity positions width ≤
      prepareBound κ rows capacity positions limit :=
    al r (lw .vectorMap r r (al r (al (w_predictBound_mono κ positions fits) r)))
  have srv : serveBound κ rows width ≤ serveBound κ rows limit :=
    al (w_predictAllBound_mono κ rows fits)
      (al (w_predictAllBound_mono κ metaCount.word.toNat fits) r)
  have optB : optionBranchBound κ rows capacity positions units width ≤
      optionBranchBound κ rows capacity positions units limit :=
    al (w_potentialBound_mono κ fits)
      (al r (al (al (w_predictAllBound_mono κ metaCount.word.toNat fits) r)
        (al r (al r (al (w_decideBound_mono κ rows capacity fits)
          (al (w_stepOptionBound_mono κ rows capacity positions fits)
            (al (w_closeOptionBound_mono κ rows capacity positions fits)
              (w_atBoundaryBound_mono κ rows capacity positions units fits))))))))
  al prep (al srv (al r (al (w_primitiveBound_mono κ rows capacity fits)
    (al (w_atBoundaryBound_mono κ rows capacity positions units fits) optB))))

abbrev chooseBound (κ : Costs) (interface : Interface) (config : Features.Config)
    (dimension : Dimension) : Nat :=
  κ .choose + (frameBound κ interface dimension.capacity config +
    selectBound κ interface.actions.word.toNat dimension.capacity
      (rankDimension dimension).capacity config.units.count
      (frameWidth interface config))

theorem chooseSelected_work (κ : Costs)
    (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (selects : order ≠ .actThenLearn) (percept : Percept interface) :
    (chooseSelected κ state order selects percept).work ≤
      chooseBound κ interface config dimension :=
  Costed.bind_work_le (Nat.le_refl _) fun _ =>
    Costed.bind_work_le (frame_work κ state.advanceClock percept.frame) fun _ =>
      Nat.le_trans (selectRun_work κ _ _ _ _ _ _)
        (selectBound_mono κ _ _ _ _ (Agent.frame_length _ percept.frame))

def SiteBounds (words κ : Costs) : Prop := ∀ site, words site ≤ κ site

private theorem zeroBound_costs {w κ : Costs} (b : SiteBounds w κ) (c : Nat) :
    zeroBound w c ≤ zeroBound κ c :=
  al (ml r (lc .replicate (b .visit) r)) (b _)

private theorem firstLoopBound_costs {w κ : Costs} (b : SiteBounds w κ) (n : Nat) :
    firstLoopBound w n ≤ firstLoopBound κ n :=
  al (al (b _) (ml r (al (al (b _) (b _)) (b _)))) (al (b _) (b _))

private theorem secondLoopBound_costs {w κ : Costs} (b : SiteBounds w κ) (n : Nat) :
    secondLoopBound w n ≤ secondLoopBound κ n :=
  al (al (al (al (lw .map (b _) r (b _)) (lw .foldl (b _) r (b _))) (lw .foldl (b _) r (b _)))
    (b _)) (pm (b _) r (b _))

private theorem stepBound_costs {w κ : Costs} (b : SiteBounds w κ) (c n : Nat) :
    stepBound w c n ≤ stepBound κ c n :=
  al (al (al (lw .foldl (b _) r (b _)) (firstLoopBound_costs b c)) (secondLoopBound_costs b n))
    (b _)

private theorem beginBound_costs {w κ : Costs} (b : SiteBounds w κ) (c n : Nat) :
    beginBound w c n ≤ beginBound κ c n :=
  al (al (al (zeroBound_costs b c) (lw .foldl (b _) r (b _))) (secondLoopBound_costs b n)) (b _)

private theorem terminalBound_costs {w κ : Costs} (b : SiteBounds w κ) (c n : Nat) :
    terminalBound w c n ≤ terminalBound κ c n :=
  al (al (firstLoopBound_costs b n) (zeroBound_costs b c)) (b _)

private theorem planBound_costs {w κ : Costs} (b : SiteBounds w κ) (n : Nat) :
    planBound w n ≤ planBound κ n :=
  al (al (al (al (lw .foldl (b _) r (b _)) (lw .map (b _) r (b _))) (lw .foldl (b _) r (b _)))
    (pm (b _) r (b _))) (b _)

private theorem creditBound_costs {w κ : Costs} (b : SiteBounds w κ) (c : Nat) :
    creditBound w c ≤ creditBound κ c :=
  al (al (b _) (firstLoopBound_costs b c)) (al (b _) (al (b _) (zeroBound_costs b c)))

private theorem predictAllBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows width : Nat) :
    predictAllBound w rows width ≤ predictAllBound κ rows width :=
  lw .vectorMap (b _) r (lw .foldl (b _) r (b _))

private theorem clearBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c : Nat) :
    clearBound w rows c ≤ clearBound κ rows c :=
  al (lw .vectorMap (b _) r (al (b _) (zeroBound_costs b c))) (b _)

private theorem creditStepBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    creditStepBound w rows c width ≤ creditStepBound κ rows c width :=
  al (creditBound_costs b c) (al (secondLoopBound_costs b width)
    (al (lw .mapFinIdx (b _) r (creditBound_costs b c)) (b _)))

private theorem releaseBound_costs {w κ : Costs} (b : SiteBounds w κ) (c : Nat) :
    releaseBound w c ≤ releaseBound κ c :=
  al (lw .foldlArray (b _) r (b _)) (b _)

private theorem stopBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c : Nat) :
    stopBound w rows c ≤ stopBound κ rows c :=
  al (lw .vectorMap (b _) r (al (creditBound_costs b c) (al (b _) (releaseBound_costs b c)))) (b _)

private theorem terminalCreditBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c : Nat) :
    terminalCreditBound w rows c ≤ terminalCreditBound κ rows c :=
  al (b _) (al (lw .vectorMap (b _) r (al (b _) (firstLoopBound_costs b c)))
    (clearBound_costs b rows c))

private theorem bestBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    bestBound w s ≤ bestBound κ s :=
  al (b _) (al (lc .toList (b _) r) (al (lc .drop (b _) r) (lw .foldl (b _) r (b _))))

private theorem candidatesBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    candidatesBound w s ≤ candidatesBound κ s :=
  al (bestBound_costs b s)
    (al (b _) (al (lc .finRange (b _) r) (lw .filter (b _) r (b _))))

private theorem greedyBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    greedyBound w s ≤ greedyBound κ s :=
  al (candidatesBound_costs b s) (al (al (al (pm (b _) r (b _)) (b _)) (lc .length (b _) r))
    (lc .range (b _) r))

private theorem probabilitiesBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    probabilitiesBound w s ≤ probabilitiesBound κ s :=
  al (al (al (al (candidatesBound_costs b s) (lc .length (b _) r)) (bestBound_costs b s)) (b _))
    (lw .vectorMap (b _) r (b _))

private theorem persistentBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    persistentBound w s ≤ persistentBound κ s :=
  al (b _) (al (greedyBound_costs b s) (probabilitiesBound_costs b s))

private theorem policyStepBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    policyStepBound w rows c width ≤ policyStepBound κ rows c width :=
  al (b _) (al (b _) (creditStepBound_costs b rows c width))

private theorem normalizedBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    normalizedBound w s ≤ normalizedBound κ s :=
  al (al (al (lc .toList (b _) r) (lw .map (b _) r (b _))) (lw .foldl (b _) r (b _))) (b _)

private theorem rateBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c : Nat) :
    rateBound w rows c ≤ rateBound κ rows c :=
  al (al (lc .toList (b _) r) (lw .foldl (b _) r (al (normalizedBound_costs b c) (b _)))) (b _)

private theorem expectedBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    expectedBound w s ≤ expectedBound κ s :=
  al (b _) (al (lc .toList (b _) r) (al (lw .foldl (b _) r (b _))
    (al (bestBound_costs b s) (al (b _) (al (lw .foldl (b _) r (b _)) (b _))))))

private theorem comparisonBound_costs {w κ : Costs} (b : SiteBounds w κ) (s : Nat) :
    comparisonBound w s ≤ comparisonBound κ s :=
  al (expectedBound_costs b s) (bestBound_costs b s)

private theorem metaRateBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c : Nat) :
    metaRateBound w rows c ≤ metaRateBound κ rows c :=
  al (rateBound_costs b metaCount.word.toNat c) (rateBound_costs b rows c)

private theorem frameBound_costs {w κ : Costs} (b : SiteBounds w κ)
    (interface : Interface) (c : Nat) (config : Features.Config) :
    frameBound w interface c config ≤ frameBound κ interface c config :=
  have words : wordsBound w interface.words interface.layout.length ≤
      wordsBound κ interface.words interface.layout.length :=
    al (al (pm (b _) r (b _)) (pm (b _) r (b _))) (lc .append (b _) r)
  have proj : projectionBound w ≤ projectionBound κ :=
    al (al (al (lc .toList (b _) r) (lc .zipIdx (b _) r)) (lw .map (b _) r (b _)))
      (lc .sum (al (b _) (b _)) r)
  have tiled : tiledBound w config.tilings.toNat (interface.words + interface.layout.length) ≤
      tiledBound κ config.tilings.toNat (interface.words + interface.layout.length) :=
    al (lc .range (b _) r)
      (lw .flatMap (b _) r (al (lw .map (b _) r (b _)) (lc .flatMapResult (b _) r)))
  have uniq : uniqueBound w c (config.tilings.toNat * (interface.words + interface.layout.length) +
      config.units.count) ≤
      uniqueBound κ c (config.tilings.toNat * (interface.words + interface.layout.length) +
        config.units.count) :=
    al (al (lc .replicate (b _) r) (lw .foldl (b _) r (b _))) (lc .reverse (b _) r)
  have enc : encodeBound w c config.tilings.toNat (interface.words + interface.layout.length)
      config.units.count ≤
      encodeBound κ c config.tilings.toNat (interface.words + interface.layout.length)
        config.units.count :=
    al (al (al tiled (al (lc .finRange (b _) r) (lw .filterMap (b _) r (b _))))
      (lc .append (b _) r)) uniq
  al (al words (lw .ofFn (b _) r (al proj (b _)))) enc

private theorem inputBound_costs {w κ : Costs} (b : SiteBounds w κ) (width : Nat) :
    inputBound w width ≤ inputBound κ width :=
  al (b _) (al (lc .contains (al (b _) (b _)) r) (lc .append (b _) r))

private theorem rowInputBound_costs {w κ : Costs} (b : SiteBounds w κ) (width : Nat) :
    rowInputBound w width ≤ rowInputBound κ width :=
  al (lw .filterMap (b _) r (b _)) (al (b _) (al (b _) (inputBound_costs b width)))

private theorem rankedValuesBound_costs {w κ : Costs} (b : SiteBounds w κ) (p : Nat) :
    rankedValuesBound w p ≤ rankedValuesBound κ p :=
  al (al (al (b _) (lc .finRange (b _) r)) (lw .filterMap (b _) r (b _)))
    (lw .vectorMap (b _) r (lw .foldl (b _) r (b _)))

private theorem predictBound_costs {w κ : Costs} (b : SiteBounds w κ) (p width : Nat) :
    predictBound w p width ≤ predictBound κ p width :=
  have expAt : expectedAtBound w p (width + 1) ≤ expectedAtBound κ p (width + 1) :=
    lw .vectorMap (b _) r (al (lw .foldl (b _) r (b _)) (b _))
  have outV : outcomeValuesBound w p width ≤ outcomeValuesBound κ p width :=
    al (al (al (rowInputBound_costs b width) expAt) (rankedValuesBound_costs b p))
      (lw .ofFn (b _) r (al (lw .foldl (b _) r (b _)) (b _)))
  al (al (b _) (inputBound_costs b width))
    (al (al (ml r (lw .foldl (b _) r (b _)))
      (al outV (comparisonBound_costs b metaCount.word.toNat))) (b _))

private theorem updateRowsBound_costs {w κ : Costs} (b : SiteBounds w κ) (p : Nat)
    {r1 r2 d1 d2 : Nat} (hr : r1 ≤ r2) (hd : d1 ≤ d2) :
    updateRowsBound w p r1 d1 ≤ updateRowsBound κ p r2 d2 :=
  al (lw .mapFinIdx (b _) r hr) (al (lw .mapFinIdx (b _) r hd) (b _))

private theorem modelBeginBound_costs {w κ : Costs} (b : SiteBounds w κ) (c p width : Nat) :
    modelBeginBound w c p width ≤ modelBeginBound κ c p width :=
  have tb : transitionBeginBound w p width ≤ transitionBeginBound κ p width :=
    al (rowInputBound_costs b width) (al (b _)
      (updateRowsBound_costs b p (al (b _) (beginBound_costs b p (width + 1)))
        (al (b _) (beginBound_costs b p (width + 1)))))
  al (al (b _) (inputBound_costs b width))
    (al (ml r (al (b _) (beginBound_costs b c (width + 1)))) (al tb (b _)))

private theorem modelStepBound_costs {w κ : Costs} (b : SiteBounds w κ) (c p width : Nat) :
    modelStepBound w c p width ≤ modelStepBound κ c p width :=
  have ts : transitionStepBound w p width ≤ transitionStepBound κ p width :=
    al (rowInputBound_costs b width) (al (b _)
      (updateRowsBound_costs b p (al (b _) (stepBound_costs b p (width + 1)))
        (al (b _) (stepBound_costs b p (width + 1)))))
  al (al (b _) (inputBound_costs b width))
    (al (ml r (al (b _) (stepBound_costs b c (width + 1)))) (al ts (b _)))

private theorem outcomeBound_costs {w κ : Costs} (b : SiteBounds w κ) (p width : Nat) :
    outcomeBound w p width ≤ outcomeBound κ p width :=
  have ind : indicatorBound w width p ≤ indicatorBound κ width p :=
    al (al (lw .filterMap (b _) r (b _)) (al (b _) (lc .replicate (b _) r)))
      (lw .foldl (b _) r (b _))
  al ind (al (predictAllBound_costs b metaCount.word.toNat width)
    (al (rankedValuesBound_costs b p) (al (comparisonBound_costs b metaCount.word.toNat)
      (al (comparisonBound_costs b metaCount.word.toNat)
        (al (lw .ofFn (b _) r (b _)) r)))))

private theorem modelTerminalWorkBound_costs {w κ : Costs} (b : SiteBounds w κ)
    (c p width : Nat) :
    modelTerminalWorkBound w c p width ≤ modelTerminalWorkBound κ c p width :=
  have mt : ∀ k, modelTerminalBound w k ≤ modelTerminalBound κ k := fun k =>
    al (b _) (terminalBound_costs b k k)
  al (outcomeBound_costs b p width) (al (ml r (mt c))
    (al (al (b _) (updateRowsBound_costs b p (al (b _) (mt p)) (al (b _) (mt p)))) (b _)))

private theorem modelStopBound_costs {w κ : Costs} (b : SiteBounds w κ) (c p width : Nat) :
    modelStopBound w c p width ≤ modelStopBound κ c p width :=
  have st : ∀ k, stopTrajectoryBound w k ≤ stopTrajectoryBound κ k := fun k =>
    al (b _) (al (al (b _) (firstLoopBound_costs b k)) (al (b _) (releaseBound_costs b k)))
  al (outcomeBound_costs b p width) (al (ml r (st c))
    (al (al (b _) (updateRowsBound_costs b p (al (b _) (st p)) (al (b _) (st p)))) (b _)))

private theorem optionStepBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    optionStepBound w rows c width ≤ optionStepBound κ rows c width :=
  al (persistentBound_costs b rows) (al (b _) (policyStepBound_costs b rows c width))

private theorem stepOptionBound_costs {w κ : Costs} (b : SiteBounds w κ)
    (rows c p width : Nat) :
    stepOptionBound w rows c p width ≤ stepOptionBound κ rows c p width :=
  al (b _) (al (optionStepBound_costs b rows c width) (modelStepBound_costs b c p width))

private theorem closeOptionBound_costs {w κ : Costs} (b : SiteBounds w κ)
    (rows c p width : Nat) :
    closeOptionBound w rows c p width ≤ closeOptionBound κ rows c p width :=
  al (b _) (al (metaRateBound_costs b rows c)
    (al (al (b _) (terminalCreditBound_costs b rows c))
      (modelTerminalWorkBound_costs b c p width)))

private theorem frozenBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    frozenBound w rows c width ≤ frozenBound κ rows c width :=
  al (rateBound_costs b rows c) (al (predictAllBound_costs b rows width) (b _))

private theorem decideBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    decideBound w rows c width ≤ decideBound κ rows c width :=
  al (frozenBound_costs b rows c width) (al (b _) (comparisonBound_costs b rows))

private theorem settleBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c p width : Nat) :
    settleBound w rows c p width ≤ settleBound κ rows c p width :=
  al (decideBound_costs b rows c width)
    (al (al (al (b _) (al (expectedBound_costs b rows) (b _)))
        (al (stopBound_costs b rows c) (modelStepBound_costs b c p width)))
      (al (stopBound_costs b rows c) (al (b _) (modelStopBound_costs b c p width))))

private theorem planFreeBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c p width : Nat) :
    planFreeBound w rows c p width ≤ planFreeBound κ rows c p width :=
  have look : ∀ k, lookAheadBound w p k ≤ lookAheadBound κ p k := fun k =>
    al (predictBound_costs b p k) (al (al (planBound_costs b k) (b _)) (b _))
  al (b _) (al (metaRateBound_costs b rows c)
    (al (al (lw .foldl (b _) r (al (look width) (b _)))
      (lw .foldl (b _) r (al (look c) r))) (b _)))

private theorem learnerInitialBound_costs {w κ : Costs} (b : SiteBounds w κ) (c : Nat) :
    learnerInitialBound w c ≤ learnerInitialBound κ c :=
  al (lc .replicate (b _) r) (al (lc .replicate (b _) r) (al (lc .replicate (b _) r)
    (al (zeroBound_costs b c) (b _))))

private theorem tabulateBound_costs {w κ : Costs} (b : SiteBounds w κ) (c p : Nat) :
    tabulateBound w c p ≤ tabulateBound κ c p :=
  al (al (b _) (lc .finRange (b _) r)) (al (lc .replicate (b _) r) (lw .foldl (b _) r (b _)))

private theorem candidateListBound_costs {w κ : Costs} (b : SiteBounds w κ) (u : Nat) :
    candidateListBound w u ≤ candidateListBound κ u :=
  al (lc .finRange (b _) r) (lw .filterMap (b _) r (b _))

private theorem rankedBound_costs {w κ : Costs} (b : SiteBounds w κ) (cnt sz : Nat) :
    rankedBound w cnt sz ≤ rankedBound κ cnt sz :=
  pm (b _) r (al (lw .foldl (b _) r (b _)) (lw .filter (b _) r (b _)))

private theorem refreshFreeBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c p u : Nat) :
    refreshFreeBound w rows c p u ≤ refreshFreeBound κ rows c p u :=
  have ctrlI : controllerInitialBound w rows c ≤ controllerInitialBound κ rows c :=
    al (lw .ofFn (b _) r (learnerInitialBound_costs b c)) (b _)
  have transI : transitionInitialBound w c p ≤ transitionInitialBound κ c p :=
    al (al (al (b _) (lc .replicate (b _) r)) (tabulateBound_costs b c p))
      (al (learnerInitialBound_costs b p)
        (al (al (b _) (lc .replicate (b _) r)) (al (lc .replicate (b _) r) r)))
  have inst : installBound w rows c p ≤ installBound κ rows c p :=
    al (b _) (al (al ctrlI (al (al (learnerInitialBound_costs b c) transI) r))
      (al (learnerInitialBound_costs b c) (b _)))
  have refR : refreshRankedBound w rows c p u ≤ refreshRankedBound κ rows c p u :=
    al (lw .vectorMap (b _) r (b _)) (al (al (al (candidateListBound_costs b u)
        (rankedBound_costs b Acorn.FeatureConstants.skillCount u)) (b _))
      (lw .foldl (b _) r inst))
  have slots : rankedSlotsBound w p u ≤ rankedSlotsBound κ p u :=
    al (b _) (al (candidateListBound_costs b u)
      (al (rankedBound_costs b p u) (lw .map (b _) r (b _))))
  have merged : mergedBound w p p ≤ mergedBound κ p p :=
    al (lc .toList (b _) r) (al (lc .dropLast (b _) r)
      (al (lw .map (b _) r (lc .contains (al (b _) (b _)) r))
        (al (lw .filter (b _) r (lc .contains (al (b _) (b _)) r))
          (al (lc .fillVacant (b _) r) (al (lc .append (b _) r) (lc .toArray (b _) r))))))
  have rrk : rankedRerankBound w c p p ≤ rankedRerankBound κ c p p :=
    al merged (al (lc .vectorEq (al (b _) (b _)) r) (tabulateBound_costs b c p))
  have chg : changedBound w p ≤ changedBound κ p :=
    al (al (b _) (lc .finRange (b _) r)) (lw .filter (b _) r (b _))
  have fgt : forgetBound w p p ≤ forgetBound κ p p :=
    al (b _) (lw .mapFinIdx (b _) r (al (lc .contains (al (b _) (b _)) r)
      (al (learnerInitialBound_costs b p)
        (lw .foldl (b _) r (al (b _) (al (b _) (lw .findIdx (b _) r (b _))))))))
  have cols : columnsBound w p p ≤ columnsBound κ p p :=
    lw .vectorMap (b _) r (lw .foldl (b _) r
      (al (b _) (al (b _) (al (b _) (lw .findIdx (b _) r (b _))))))
  have trk : transitionRerankBound w c p p ≤ transitionRerankBound κ c p p :=
    al rrk (al chg (al fgt (al cols r)))
  al (b _) (al refR (al slots (lw .vectorMap (b _) r trk)))

private theorem primitiveBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c width : Nat) :
    primitiveBound w rows c width ≤ primitiveBound κ rows c width :=
  al (metaRateBound_costs b rows c)
    (al (al (predictAllBound_costs b rows width) (b _)) (al (persistentBound_costs b rows) (b _)))

private theorem potentialBound_costs {w κ : Costs} (b : SiteBounds w κ) (width : Nat) :
    potentialBound w width ≤ potentialBound κ width :=
  al (al (b _) (lc .contains (al (b _) (b _)) r)) (b _)

private theorem dispatchBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c p width : Nat) :
    dispatchBound w rows c p width ≤ dispatchBound κ rows c p width :=
  al (al (b _) (policyStepBound_costs b metaCount.word.toNat c width))
    (al (b _) (al (primitiveBound_costs b rows c width) (al (potentialBound_costs b width)
      (al (metaRateBound_costs b rows c) (al (metaRateBound_costs b rows c)
        (al (comparisonBound_costs b metaCount.word.toNat)
          (al (settleBound_costs b rows c p width)
            (al (al (al (clearBound_costs b rows c) (al (b _) (frozenBound_costs b rows c width)))
                (modelBeginBound_costs b c p width))
              (stepOptionBound_costs b rows c p width)))))))))

private theorem atBoundaryBound_costs {w κ : Costs} (b : SiteBounds w κ)
    (rows c p u width : Nat) :
    atBoundaryBound w rows c p u width ≤ atBoundaryBound κ rows c p u width :=
  have drawM : drawMetaBound w rows c width ≤ drawMetaBound κ rows c width :=
    al (metaRateBound_costs b rows c)
      (al (al (predictAllBound_costs b metaCount.word.toNat width) (b _))
        (al (al (b _) (max_le' (b _) (greedyBound_costs b metaCount.word.toNat))) (b _)))
  al (refreshFreeBound_costs b rows c p u) (al (planFreeBound_costs b rows c p width)
    (al drawM (al (b _) (al (closeOptionBound_costs b rows c p width)
      (dispatchBound_costs b rows c p width)))))

private theorem selectBound_costs {w κ : Costs} (b : SiteBounds w κ) (rows c p u width : Nat) :
    selectBound w rows c p u width ≤ selectBound κ rows c p u width :=
  have prep : prepareBound w rows c p width ≤ prepareBound κ rows c p width :=
    al (b _) (lw .vectorMap (b _) r (al (metaRateBound_costs b rows c)
      (al (predictBound_costs b p width) (b _))))
  have srv : serveBound w rows width ≤ serveBound κ rows width :=
    al (predictAllBound_costs b rows width)
      (al (predictAllBound_costs b metaCount.word.toNat width) (al (lw .ofFn (b _) r (b _)) (b _)))
  have optB : optionBranchBound w rows c p u width ≤ optionBranchBound κ rows c p u width :=
    al (potentialBound_costs b width) (al (metaRateBound_costs b rows c)
      (al (al (predictAllBound_costs b metaCount.word.toNat width) (b _))
        (al (comparisonBound_costs b metaCount.word.toNat) (al (metaRateBound_costs b rows c)
          (al (decideBound_costs b rows c width) (al (stepOptionBound_costs b rows c p width)
            (al (closeOptionBound_costs b rows c p width)
              (atBoundaryBound_costs b rows c p u width))))))))
  al prep (al srv (al (b _) (al (primitiveBound_costs b rows c width)
    (al (atBoundaryBound_costs b rows c p u width) optB))))

theorem chooseBound_mono {words κ : Costs} (bounds : SiteBounds words κ) (interface : Interface)
    (config : Features.Config) (dimension : Dimension) :
    chooseBound words interface config dimension ≤ chooseBound κ interface config dimension :=
  al (bounds _) (al (frameBound_costs bounds interface dimension.capacity config)
    (selectBound_costs bounds interface.actions.word.toNat dimension.capacity
      (rankDimension dimension).capacity config.units.count (frameWidth interface config)))

theorem choose_learnThenAct (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    state.choose .learnThenAct percept = state.chooseSelected .learnThenAct (by decide) percept :=
  rfl

theorem choose_work (κ : Costs)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (chooseSelected κ state .learnThenAct (by decide) percept).val =
        state.choose .learnThenAct percept ∧
      (chooseSelected κ state .learnThenAct (by decide) percept).work ≤
        chooseBound κ interface config dimension :=
  ⟨rfl, chooseSelected_work κ state .learnThenAct (by decide) percept⟩

theorem choose_words {words κ : Costs} (bounds : SiteBounds words κ)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (chooseSelected words state .learnThenAct (by decide) percept).work ≤
      chooseBound κ interface config dimension :=
  Nat.le_trans (chooseSelected_work words state .learnThenAct (by decide) percept)
    (chooseBound_mono bounds interface config dimension)

end AcornVerif.Resource.Twin
