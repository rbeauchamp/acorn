module

public import Init

public section

namespace AcornOwnership.Handcrafted
open Lean

def anchors : Array (Name × Name × Name) := #[
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.act_parts, `Acorn.Handcrafted.Agent.act),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.act_parts,
    `Acorn.Handcrafted.Agent.actOrdered),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.choose_keeps,
    `Acorn.Handcrafted.Agent.choose),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Chosen.learn_rng,
    `Acorn.Handcrafted.Chosen.learn),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.actOrdered_undrawn,
    `Acorn.Handcrafted.Agent.choose),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.actOrdered_unplanned,
    `Acorn.Handcrafted.Agent.actOrdered),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.TemporalControl.atBoundary_unplanned,
    `Acorn.Handcrafted.TemporalControl.atBoundary),
  (`Acorn.Handcrafted.DrawFirst, `Acorn.Handcrafted.TemporalControl.settle_framed,
    `Acorn.Handcrafted.TemporalControl.settle),
  (`Acorn.Handcrafted.DrawFirst, `Acorn.Handcrafted.TemporalControl.drawFirst_total,
    `Acorn.Handcrafted.TemporalControl.drawFirst),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.TemporalControl.drawFirst_keeps,
    `Acorn.Handcrafted.TemporalControl.drawFirst),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.choose_reward,
    `Acorn.Handcrafted.Agent.choose),
  (`Acorn.Handcrafted.StepParts, `Acorn.Handcrafted.Agent.choose_drawn,
    `Acorn.Handcrafted.TemporalControl.drawFirst),
  (`Acorn.Handcrafted.DrawFirst, `Acorn.Handcrafted.TemporalControl.settle_started,
    `Acorn.Handcrafted.TemporalControl.startOption),
  (`Acorn.Handcrafted.GridWorld, `Acorn.Handcrafted.Grid.interface_timing,
    `Acorn.Handcrafted.Grid.interface),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.channel_clear,
    `Acorn.Handcrafted.Microduck.channel),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.entries_distinct,
    `Acorn.Handcrafted.Microduck.entries),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.entries_presence,
    `Acorn.Handcrafted.Microduck.entries),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.entries_depth,
    `Acorn.Handcrafted.Microduck.entries),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.entries_gravity,
    `Acorn.Handcrafted.Microduck.entries),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.upright_iff,
    `Acorn.Handcrafted.Microduck.upright),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.fresh_level,
    `Acorn.Handcrafted.Microduck.fresh),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.symbol_valid,
    `Acorn.Handcrafted.Microduck.symbol),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.symbols_zone,
    `Acorn.Handcrafted.Microduck.symbols),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.near_clear,
    `Acorn.Handcrafted.Microduck.clear),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.achieved_iff,
    `Acorn.Handcrafted.Microduck.achieved),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.arm_held,
    `Acorn.Handcrafted.Microduck.arm),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.became_injective,
    `Acorn.Handcrafted.Microduck.became),
  (`Acorn.Handcrafted.Microduck, `Acorn.Handcrafted.Microduck.interface_timing,
    `Acorn.Handcrafted.Microduck.interface),
  (`Acorn.Handcrafted.Agent, `Acorn.Handcrafted.Agent.restore_exact,
    `Acorn.Handcrafted.Agent.restore)
]

end AcornOwnership.Handcrafted
