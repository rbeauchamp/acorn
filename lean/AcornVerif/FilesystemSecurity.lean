module

public import Acorn.Host.Checkpoint.IO

public section

namespace AcornVerif.FilesystemSecurity

open Acorn.Checkpoint

theorem checkpointFileRights_spec :
    checkpointFileRights.user = { read := true, write := true, execution := false } ∧
    checkpointFileRights.group = { read := false, write := false, execution := false } ∧
    checkpointFileRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl⟩

theorem admitCheckpointFileType_iff (kind : IO.FS.FileType) :
    admitCheckpointFileType kind = true ↔ kind = .file := by
  cases kind <;> simp [admitCheckpointFileType]

theorem admitCheckpointFileType_refuses_symlinks_and_special :
    admitCheckpointFileType .symlink = false ∧
    admitCheckpointFileType .dir = false ∧
    admitCheckpointFileType .other = false :=
  ⟨rfl, rfl, rfl⟩

end AcornVerif.FilesystemSecurity
