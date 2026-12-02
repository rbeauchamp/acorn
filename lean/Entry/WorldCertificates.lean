module

public import AcornWorlds.CertificateDriver

public section

def main (arguments : List String) : IO UInt32 :=
  Acorn.Host.CertificateDriver.main arguments
