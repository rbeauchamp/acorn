module

public import Acorn.Host.Viewer.HttpServer

@[expose] public section

namespace NativeApp

def viewerAssets : Acorn.Host.Viewer.ViewerAssets where
  stylesheet := Acorn.Host.Viewer.viewerStylesheet

end NativeApp
