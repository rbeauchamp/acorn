module

public import Acorn.Host.CertificateDriver

public section

def main (arguments : List String) : IO UInt32 :=
  Acorn.Host.CertificateDriver.main arguments
