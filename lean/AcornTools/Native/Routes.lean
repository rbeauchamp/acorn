module

public import AcornTools.Native.IRCheck
import AcornTools.Native.Routes.Numerics
import AcornTools.Native.Routes.Features
import AcornTools.Native.Routes.Learner
import AcornTools.Native.Routes.Temporal
import AcornTools.Native.Routes.Host
import AcornTools.Native.Routes.Viewer
import AcornTools.Native.Routes.Entry
import AcornTools.Native.Routes.Codecs

public section

namespace AcornNativeRoutes
open Lean AcornNativeIRCheck

def registeredShards : Array Name := #[
  `AcornTools.Native.Routes.Numerics,
  `AcornTools.Native.Routes.Features,
  `AcornTools.Native.Routes.Learner,
  `AcornTools.Native.Routes.Temporal,
  `AcornTools.Native.Routes.Host,
  `AcornTools.Native.Routes.Viewer,
  `AcornTools.Native.Routes.Entry,
  `AcornTools.Native.Routes.Codecs
]

def routes : Array RouteSpec :=
  Numerics.routes ++
  Features.routes ++
  Learner.routes ++
  Temporal.routes ++
  Host.routes ++
  Viewer.routes ++
  Entry.routes ++
  Codecs.routes

def closures : Array ClosureSpec :=
  Numerics.closures ++
  Features.closures ++
  Learner.closures ++
  Temporal.closures ++
  Host.closures ++
  Viewer.closures ++
  Entry.closures ++
  Codecs.closures

def selfTailJumps : Array SelfTailJumpSpec :=
  Numerics.selfTailJumps ++
  Features.selfTailJumps ++
  Learner.selfTailJumps ++
  Temporal.selfTailJumps ++
  Host.selfTailJumps ++
  Viewer.selfTailJumps ++
  Entry.selfTailJumps ++
  Codecs.selfTailJumps

end AcornNativeRoutes
