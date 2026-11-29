module

import AcornTools.Boundary.Audit

public section

unsafe def main (args : List String) : IO UInt32 :=
  AcornBoundaryAudit.command args
