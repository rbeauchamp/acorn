module

public import AcornContracts.Json
public import Acorn.Host.Control
public import Acorn.Host.Telemetry.Line

@[expose] public section

namespace AcornVerif.IpcJsonSecurity

open Acorn Acorn.Host

theorem ipc_line_capacity_exact : Acorn.Host.Viewer.lineCapacity = 1048576 := rfl

theorem ipc_line_bytes_bounded (line : Acorn.Host.Viewer.LineBytes) :
    line.bytes.size ≤ 1048576 :=
  line.bounded

theorem control_line_capacity_exact : Acorn.Host.controlLineCapacity = 4096 := rfl

theorem control_line_bytes_bounded (line : Acorn.Host.ControlLineBytes) :
    line.bytes.size ≤ 4096 :=
  line.bounded

def feedControl : ControlLineDecoder → List UInt8 → ControlLineDecoder × List ControlLineResult
  | decoder, [] => (decoder, [])
  | decoder, byte :: rest =>
    let (next, out) := decoder.step byte
    let (final, more) := feedControl next rest
    match out with
    | none => (final, more)
    | some item => (final, item :: more)

theorem control_discard_then_newline_recovers (junk : List UInt8)
    (noNewline : ∀ b ∈ junk, b ≠ 10) :
    feedControl .discarding (junk ++ [10]) = (.reading .empty, [.oversized]) := by
  induction junk with
  | nil => rfl
  | cons b rest ih =>
    have notNl : b ≠ 10 := noNewline b List.mem_cons_self
    have tail := ih (fun x hx => noNewline x (List.mem_cons_of_mem b hx))
    show feedControl .discarding (b :: (rest ++ [10])) = _
    unfold feedControl
    rw [ControlLineDecoder.discard_suffix b notNl]
    exact tail

theorem control_stop_after_oversized (junk : List UInt8) (noNewline : ∀ b ∈ junk, b ≠ 10) :
    let (afterJunk, first) := feedControl .discarding (junk ++ [10])
    let (afterStop, second) := feedControl afterJunk [115, 116, 111, 112, 10]
    first = [.oversized] ∧ afterStop = .reading .empty ∧
      (∃ line, second = [.line line] ∧ line.bytes = ⟨#[115, 116, 111, 112]⟩) ∧
      parseControl "stop" = .stop ∧ StopState.running.receive .stop = .requested := by
  rw [control_discard_then_newline_recovers junk noNewline]
  exact ⟨rfl, rfl, ⟨⟨⟨#[115, 116, 111, 112]⟩, by decide⟩, rfl, rfl⟩,
    parseControl_stop, StopState.receive_stop .running⟩

theorem json_keyset_logarithmic_height (keys : List String) :
    let set := keys.foldl Json.KeySet.insert .leaf
    set.Ordered ∧ (∀ k, set.contains k = true ↔ k ∈ keys) ∧
      ∃ bh, set.RedBlack bh ∧ set.IsBlack ∧ set.height ≤ 2 * bh ∧
        2 ^ bh ≤ set.size + 1 :=
  Json.KeySet.fold_redBlack_bound keys

theorem json_parseBounded_sound_and_equiv (cap : Nat) (text : String) (v : Json.Value) :
    Json.parseBounded cap text = .ok v ↔ Json.parse text = .ok v ∧ v.WithinItems cap :=
  Json.parseBounded_ok_iff cap text v

theorem json_parseBounded_refuses_large_container (cap : Nat) (text : String) (v : Json.Value)
    (parsed : Json.parse text = .ok v) (exceeds : ¬v.WithinItems cap) :
    (Json.parseBounded cap text).isOk = false :=
  Json.parseBounded_refuses_exceeding cap text v parsed exceeds

end AcornVerif.IpcJsonSecurity
