module

public import AcornTools.Native.IRCheck

public section

namespace AcornNativeRoutes.Viewer
open AcornNativeIRCheck

def routes : Array RouteSpec := #[
  { owner := `Acorn.Host.Control,
    subject := .privateFn `Acorn.Host.closeCommandSource,
    calls := #[
      .cPrimitive "lean_io_cancel",
      .cPrimitive "lean_io_process_child_try_wait",
      .cPrimitive "lean_io_process_child_kill",
      .cPrimitive "lean_io_process_child_wait"] },
  { owner := `Acorn.Host.Control,
    subject := .privateFn `Acorn.Host.ClosedCommandSource.join,
    calls := #[.cPrimitive "lean_task_get_own"] },
  { owner := `Acorn.Host.Control,
    subject := .lambda `Acorn.Host.StopFlag.withCommands 1,
    calls := #[
      .privateDecl `Acorn.Host.Control `Acorn.Host.closeCommandSource,
      .privateDecl `Acorn.Host.Control `Acorn.Host.ClosedCommandSource.join] },
  { owner := `Acorn.Host.Control,
    subject := .logical `Acorn.Host.StopFlag.withCommands,
    calls := #[
      .cPrimitive "lean_io_process_spawn",
      .cPrimitive "lean_io_as_task",
      .lambda `Acorn.Host.StopFlag.withCommands 1,
      .lambda `Acorn.Host.StopFlag.withCommands 1] }
]

def closures : Array ClosureSpec := #[]

def selfTailJumps : Array SelfTailJumpSpec := #[]

end AcornNativeRoutes.Viewer
