module

public import Acorn.Host.Viewer.WorldMemory
public import Acorn.Host.Viewer.ServerFrame
public import Acorn.Host.Viewer.BrowserNat
public import Acorn.Host.Viewer.Broadcast
public import Acorn.Host.Viewer.BrowserKernel

@[expose] public section

namespace Acorn.Host.Viewer.StageBmp

def bmpWidth : Nat := 288

def bmpHeight : Nat := 160

def columns : Nat := 23

def rows : Nat := 13

def variantCount : Nat → Nat
  | 3 => 6
  | 2 => 4
  | 0 | 1 => 3
  | 4 | 6 => 2
  | _ => 1

def tileVariant (kind : Nat) (wx wy : Int) : Nat :=
  let x := wx.natAbs
  let y := wy.natAbs
  ((x * 37 + y * 89 + x * y * 13 + x * x * 3 + y * y * 5) % 997) % variantCount kind

def recentTrail (summaries : List FrameSummary) : List FrameSummary :=
  summaries.drop (summaries.length - 80)

def sensorIndex (s : FrameSummary) (wx wy : Int) : Option Nat :=
  let dx := wx - s.x
  let dy := wy - s.y
  if -5 ≤ dx && dx ≤ 5 && -5 ≤ dy && dy ≤ 5 then
    some ((dy + 5).toNat * 11 + (dx + 5).toNat)
  else none

def terrainAt (world : Option ((key : MapKey) × WorldMemory key))
    (frame : Option ServerFrame) (wx wy : Int) : Option Nat := do
  if let some f := frame then
    if let some idx := sensorIndex f.summary wx wy then return ← f.tiles[idx]?
  let ⟨key, mem⟩ ← world
  let idx ← mapIndex key.side wx wy
  let byte := mem.observations.bytes[idx.val]'(by
    rw [mem.observations.size]; exact idx.isLt)
  if byte == 255 then none else some byte.toNat

def shoreline (world : Option ((key : MapKey) × WorldMemory key))
    (frame : Option ServerFrame) (side wx wy : Int) : Nat :=
  let land (x y : Int) :=
    0 ≤ x && x < side && 0 ≤ y && y < side && (terrainAt world frame x y).any (· > 0)
  (if land wx (wy - 1) then 1 else 0) + (if land wx (wy + 1) then 2 else 0) +
    (if land (wx + 1) wy then 4 else 0) + (if land (wx - 1) wy then 8 else 0)

inductive StageState where
  | unavailable (headline : String) (detail : String) (fault : Bool)
  | available (world : Option ((key : MapKey) × WorldMemory key)) (frame : ServerFrame)
      (banner : Option (String × Bool)) (trail : List FrameSummary)

def fromSnapshot (snapshot : BroadcastSnapshot) (nowMonoMs : Nat) : StageState :=
  let lifecycle := snapshot.lifecycle
  let unaskedStop := match snapshot.detail with
    | some d => unaskedStops.contains d.transition
    | none => false
  let termWarning := snapshot.detail.bind (controlWarning lifecycle)
  let liveness := snapshot.observer.streamLiveness lifecycle unaskedStop
    snapshot.runningSinceMonoMs nowMonoMs
  let (statusText, isFault) : String × Bool :=
    match liveness with
    | .fault true => ("CORE FAILED - EXHAUSTED", true)
    | .fault false => ("CORE FAILED - RESTARTING", true)
    | .stale true => ("STREAM STALE - NO FRESH FRAMES", true)
    | .stale false => ("STREAM STALE - NO CAPTURE", true)
    | .waitingForCapture => ("AWAITING FIRST FRAME", false)
    | .busy _ =>
      match lifecycle.phaseValue with
      | .starting _ => ("CORE STARTING", false)
      | .stopping _ => ("CORE STOPPING", false)
      | .archiving => ("CORE CLEARING", false)
      | _ => ("CORE BUSY", false)
    | .idle =>
      if termWarning.isSome then ("CORE STOPPED - WARNING", true)
      else ("CORE STOPPED", false)
    | .live => ("LIVE", false)
  match snapshot.observer.latest with
  | none => .unavailable "NO TELEMETRY" statusText isFault
  | some frame =>
    let banner := if liveness == .live then none else some (statusText, isFault)
    .available snapshot.world frame banner (recentTrail snapshot.observer.summaries.values)

private def glyphRows (c : Char) : Array Nat :=
  match c.toUpper with
  | 'A' => #[0x0e, 0x11, 0x11, 0x1f, 0x11, 0x11, 0x11]
  | 'B' => #[0x1e, 0x11, 0x11, 0x1e, 0x11, 0x11, 0x1e]
  | 'C' => #[0x0e, 0x11, 0x10, 0x10, 0x10, 0x11, 0x0e]
  | 'D' => #[0x1c, 0x12, 0x11, 0x11, 0x11, 0x12, 0x1c]
  | 'E' => #[0x1f, 0x10, 0x10, 0x1e, 0x10, 0x10, 0x1f]
  | 'F' => #[0x1f, 0x10, 0x10, 0x1e, 0x10, 0x10, 0x10]
  | 'G' => #[0x0e, 0x11, 0x10, 0x17, 0x11, 0x11, 0x0f]
  | 'H' => #[0x11, 0x11, 0x11, 0x1f, 0x11, 0x11, 0x11]
  | 'I' => #[0x0e, 0x04, 0x04, 0x04, 0x04, 0x04, 0x0e]
  | 'J' => #[0x07, 0x02, 0x02, 0x02, 0x12, 0x12, 0x0c]
  | 'K' => #[0x11, 0x12, 0x14, 0x18, 0x14, 0x12, 0x11]
  | 'L' => #[0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x1f]
  | 'M' => #[0x11, 0x1b, 0x15, 0x15, 0x11, 0x11, 0x11]
  | 'N' => #[0x11, 0x19, 0x15, 0x13, 0x11, 0x11, 0x11]
  | 'O' => #[0x0e, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0e]
  | 'P' => #[0x1e, 0x11, 0x11, 0x1e, 0x10, 0x10, 0x10]
  | 'Q' => #[0x0e, 0x11, 0x11, 0x11, 0x15, 0x12, 0x0d]
  | 'R' => #[0x1e, 0x11, 0x11, 0x1e, 0x14, 0x12, 0x11]
  | 'S' => #[0x0f, 0x10, 0x10, 0x0e, 0x01, 0x01, 0x1e]
  | 'T' => #[0x1f, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04]
  | 'U' => #[0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x0e]
  | 'V' => #[0x11, 0x11, 0x11, 0x11, 0x11, 0x0a, 0x04]
  | 'W' => #[0x11, 0x11, 0x11, 0x15, 0x15, 0x1b, 0x11]
  | 'X' => #[0x11, 0x11, 0x0a, 0x04, 0x0a, 0x11, 0x11]
  | 'Y' => #[0x11, 0x11, 0x0a, 0x04, 0x04, 0x04, 0x04]
  | 'Z' => #[0x1f, 0x01, 0x02, 0x04, 0x08, 0x10, 0x1f]
  | '0' => #[0x0e, 0x11, 0x13, 0x15, 0x19, 0x11, 0x0e]
  | '1' => #[0x04, 0x0c, 0x04, 0x04, 0x04, 0x04, 0x0e]
  | '2' => #[0x0e, 0x11, 0x01, 0x06, 0x08, 0x10, 0x1f]
  | '3' => #[0x1e, 0x01, 0x01, 0x0e, 0x01, 0x01, 0x1e]
  | '4' => #[0x02, 0x06, 0x0a, 0x12, 0x1f, 0x02, 0x02]
  | '5' => #[0x1f, 0x10, 0x1e, 0x01, 0x01, 0x11, 0x0e]
  | '6' => #[0x0e, 0x10, 0x1e, 0x11, 0x11, 0x11, 0x0e]
  | '7' => #[0x1f, 0x01, 0x02, 0x04, 0x08, 0x08, 0x08]
  | '8' => #[0x0e, 0x11, 0x11, 0x0e, 0x11, 0x11, 0x0e]
  | '9' => #[0x0e, 0x11, 0x11, 0x0f, 0x01, 0x01, 0x0e]
  | '-' => #[0x00, 0x00, 0x00, 0x1f, 0x00, 0x00, 0x00]
  | ':' => #[0x00, 0x04, 0x04, 0x00, 0x04, 0x04, 0x00]
  | '/' => #[0x01, 0x02, 0x02, 0x04, 0x08, 0x08, 0x10]
  | '.' => #[0x00, 0x00, 0x00, 0x00, 0x00, 0x0c, 0x0c]
  | _ => #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def textBit (chars : Array Char) (scale x0 y0 px py : Nat) : Bool :=
  if px < x0 || py < y0 then false
  else
    let dy := (py - y0) / scale
    if dy ≥ 7 then false
    else
      let dx := (px - x0) / scale
      let charIdx := dx / 6
      let col := dx % 6
      if col ≥ 5 then false
      else
        match chars[charIdx]? with
        | none => false
        | some c =>
          let bits := (glyphRows c)[dy]?.getD 0
          ((bits >>> (4 - col)) &&& 1) == 1

private def centeredX (charCount scale : Nat) : Nat :=
  let totalW := charCount * 6 * scale
  if totalW < bmpWidth then (bmpWidth - totalW) / 2 else 4

@[no_expose] def unavailablePixel (headChars detailChars : Array Char) (fault : Bool)
    (px py : Nat) : UInt8 × UInt8 × UInt8 :=
  let inCard := 16 ≤ px && px < 272 && 36 ≤ py && py < 124
  let onBorder := inCard && (px < 18 || px ≥ 270 || py < 38 || py ≥ 122)
  if onBorder then
    if fault then (0xff, 0x7b, 0x72) else (0x48, 0x58, 0x6e)
  else if !inCard then
    (0x0a, 0x0e, 0x14)
  else
    let hx0 := centeredX headChars.size 2
    let dx0 := centeredX detailChars.size 1
    if textBit headChars 2 hx0 54 px py then
      if fault then (0xff, 0x7b, 0x72) else (0xe6, 0xed, 0xf3)
    else if textBit detailChars 1 dx0 86 px py then
      if fault then (0xff, 0x7b, 0x72) else (0xf0, 0x88, 0x3e)
    else
      (0x11, 0x16, 0x1d)

private def bannerPixel (chars : Array Char) (fault : Bool)
    (px py : Nat) : UInt8 × UInt8 × UInt8 :=
  if py == 13 then
    if fault then (0x5a, 0x2a, 0x28) else (0x4a, 0x34, 0x17)
  else
    let x0 := centeredX chars.size 1
    if textBit chars 1 x0 3 px py then
      if fault then (0xff, 0x7b, 0x72) else (0xf0, 0x88, 0x3e)
    else
      if fault then (0x23, 0x12, 0x12) else (0x20, 0x17, 0x0c)

private def terrainRgb : Nat → UInt8 × UInt8 × UInt8
  | 0 => (0x3a, 0x6e, 0xa5)
  | 1 => (0xd9, 0xc5, 0x8b)
  | 2 => (0x7d, 0xa0, 0x5e)
  | 3 => (0x5c, 0x8a, 0x3f)
  | 4 => (0x2e, 0x6b, 0x2f)
  | 5 => (0x8a, 0x8a, 0x8a)
  | 6 => (0xb0, 0xb0, 0xb0)
  | 7 => (0xd4, 0xa0, 0x17)
  | _ => (0x0a, 0x0e, 0x14)

private def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (v % 256).toUInt8).push ((v / 256) % 256).toUInt8

private def pushU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  let b0 := (v % 256).toUInt8
  let b1 := ((v / 256) % 256).toUInt8
  let b2 := ((v / 65536) % 256).toUInt8
  let b3 := ((v / 16777216) % 256).toUInt8
  (((buf.push b0).push b1).push b2).push b3

private def nightTint (phase : Nat) (rgb : UInt8 × UInt8 × UInt8) : UInt8 × UInt8 × UInt8 :=
  if phase < 4 then rgb
  else
    let depth := if phase == 4 || phase == 7 then 3 else 5
    let r := (rgb.1.toNat * (10 - depth) + 8 * depth) / 10
    let g := (rgb.2.1.toNat * (10 - depth) + 18 * depth) / 10
    let b := (rgb.2.2.toNat * (10 - depth) + 48 * depth) / 10
    (r.toUInt8, g.toUInt8, b.toUInt8)

private abbrev Rgb := UInt8 × UInt8 × UInt8

private structure Sprite where
  width : Nat
  height : Nat
  ink : Array Rgb
  pixels : ByteArray
  size_eq : pixels.size = width * height

private def spriteAsciiRow (width : Nat) (line : String) : Bool :=
  line.toList.length == width && line.toList.all fun c => c.toNat < 128

private def spriteRowsUniform (width : Nat) (lines : List String) : Bool :=
  width > 0 && !lines.isEmpty && lines.all (spriteAsciiRow width)

private def spriteRowBytes (line : String) : List UInt8 :=
  line.toList.map fun c => c.toNat.toUInt8

private theorem spriteBytes_length (width : Nat) (lines : List String)
    (hAll : lines.all (spriteAsciiRow width) = true) :
    (lines.flatMap spriteRowBytes).length = width * lines.length := by
  induction lines with
  | nil => simp
  | cons line rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hRow, hRest⟩ := hAll
    simp only [spriteAsciiRow, Bool.and_eq_true, beq_iff_eq] at hRow
    simp only [List.flatMap_cons, List.length_append, spriteRowBytes, List.length_map,
      hRow.1, ih hRest, List.length_cons, Nat.mul_succ, Nat.add_comm]

private def makeSprite (ink : Array Rgb) (lines : List String) : Sprite :=
  let width := (lines.headD "").toList.length
  if h : spriteRowsUniform width lines = true then
    let flat := lines.flatMap spriteRowBytes
    have hAll : lines.all (spriteAsciiRow width) = true := by
      simp only [spriteRowsUniform, Bool.and_eq_true] at h
      exact h.2
    ⟨width, lines.length, ink, ByteArray.mk flat.toArray, by
      change flat.toArray.size = width * lines.length
      rw [List.size_toArray]
      exact spriteBytes_length width lines hAll⟩
  else
    ⟨0, 0, ink, ByteArray.empty, rfl⟩

private def Sprite.atPixel (image : Sprite) (x y : Nat) : Option Rgb :=
  if hx : x < image.width then
    if hy : y < image.height then
      let code := image.pixels[y * image.width + x]'(by
        rw [image.size_eq]
        have h1 : y * image.width + x < (y + 1) * image.width := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have h2 : (y + 1) * image.width ≤ image.height * image.width :=
          Nat.mul_le_mul_right image.width (Nat.succ_le_of_lt hy)
        rw [Nat.mul_comm image.width image.height]
        omega)
      if code ≤ 48 then none else image.ink[code.toNat - 49]?
    else none
  else none

private def grassA : Sprite := makeSprite
  #[(0x62, 0x92, 0x53), (0x49, 0x73, 0x3f), (0xb4, 0xd5, 0x78)]
  ["............", "........11..", "............",
    "............", "....3.......", "..3.3.......",
    "..33313.....", "...2331.....", "..11221111..",
    ".....11.....", "............", "............"]

private def grassB : Sprite := makeSprite
  #[(0x70, 0x96, 0x56), (0x55, 0x7d, 0x42), (0xbc, 0xdb, 0x7c)]
  ["............", "............", ".........3..",
    ".......3.3..", ".......23231", "........221.",
    "............", "............", "..11........",
    "...11.......", "............", "............"]

private def wave : Sprite := makeSprite
  #[(0x26, 0x5d, 0x98), (0x5c, 0x9c, 0xc1), (0x93, 0xd8, 0xdc)]
  ["............", "............", ".2233.......",
    "2....22....2", "..11...2222.", "..........1.",
    "............", "............", ".......33...",
    "......22....", "......1.....", "............"]

private def dune : Sprite := makeSprite
  #[(0xba, 0x9f, 0x66), (0xf7, 0xe0, 0xa0)]
  ["............", ".......22...", ".......1....",
    "............", "............", "..22........",
    ".1111.......", "............", ".........2..",
    "........11..", "............", "............"]

private def forest : Sprite := makeSprite
  #[(0x2b, 0x59, 0x33), (0x38, 0x6b, 0x3e), (0x54, 0x88, 0x3e),
    (0x81, 0xad, 0x4e), (0xa7, 0xc9, 0x62)]
  ["............", "....4444....", "..44554443..",
    ".454433333..", ".4434332233.", "44433333223.",
    ".33333233221", ".23333322221", "..222222221.",
    "..11222211..", "....1111....", "............"]

private def fronds : Sprite := makeSprite
  #[(0x36, 0x66, 0x36), (0x42, 0x75, 0x39), (0x67, 0x97, 0x41),
    (0x8b, 0xb2, 0x53), (0xad, 0xcf, 0x6b)]
  ["............", "....44...4..", ".54..42.43..",
    "..432.343...", "..233233..3.", "....222233..",
    "....12221...", ".....111....", "..3.....44..",
    "...2.....21.", "............", "............"]

private def shrubs : Sprite := makeSprite
  #[(0x30, 0x63, 0x37), (0x45, 0x78, 0x39), (0x67, 0x95, 0x42),
    (0x84, 0xab, 0x4f), (0x9c, 0xc6, 0x5b)]
  ["............", ".......554..", "......443332",
    "...34.333222", "....2122221.", "..4454.11...",
    ".4534332....", ".4333222.4..", ".2323221..2.",
    ".122211.....", "...11.......", "............"]

private def tree : Sprite := makeSprite
  #[(0x19, 0x47, 0x35), (0x65, 0x40, 0x27), (0x22, 0x62, 0x47),
    (0x44, 0x86, 0x57), (0x76, 0xb2, 0x5d), (0xb0, 0xd3, 0x69)]
  [".....56.....", "....5633....", "....5433....",
    "...654433...", "..55433333..", "....4433....",
    "...544433...", "..55443333..", ".5444333311.",
    "11133331111.", "....12211...", ".....22....."]

private def rock : Sprite := makeSprite
  #[(0x42, 0x49, 0x67), (0x62, 0x69, 0x78), (0x89, 0x8f, 0x9c),
    (0xb9, 0xc4, 0xc5), (0xf4, 0xf2, 0xda)]
  ["............", "............", ".....444....",
    "...445544...", "..44554443..", ".4444443332.",
    ".4433333332.", ".3333333322.", ".2333332221.",
    "..22222211..", "....111.....", "............"]

private def peak : Sprite := makeSprite
  #[(0x45, 0x4f, 0x66), (0x72, 0x7d, 0x8b), (0xaf, 0xbc, 0xbd),
    (0xe9, 0xed, 0xdb)]
  ["............", "....4.......", "...444..4...",
    "...444.444..", "..43424342..", "..33223222..",
    ".3322232222.", ".3222222222.", "332221122221",
    "322211111111", ".1111111111.", "............"]

private def gold : Sprite := makeSprite
  #[(0x86, 0x55, 0x29), (0xc4, 0x84, 0x1a), (0xff, 0xa5, 0x31),
    (0xff, 0xd6, 0x4a), (0xff, 0xf1, 0x98), (0xff, 0xfc, 0xd9)]
  ["............", ".....55.....", "...566554...",
    "..55444443..", ".5544444333.", ".5444443332.",
    "..443333332.", "..433333322.", "..233322241.",
    "...22221155.", "....1111....", "............"]

private def fruit : Sprite := makeSprite
  #[(0x4c, 0x2b, 0x1a), (0x20, 0x50, 0x32), (0x7d, 0xb3, 0x55),
    (0xbd, 0x53, 0x26), (0xf7, 0x92, 0x35), (0xff, 0xed, 0xaa)]
  ["......1...22", "......1.2332", ".....122222.",
    "...11121111.", "..1555555551", ".15665555541",
    ".16555555541", ".16555555441", ".15555554441",
    "..155554441.", "..11444411..", "....1111...."]

private def stag : Sprite := makeSprite
  #[(0x3c, 0x26, 0x19), (0x87, 0x50, 0x2d), (0xd7, 0x87, 0x42),
    (0xff, 0xe2, 0xab), (0xef, 0xad, 0x67)]
  ["......4..4..", ".....14.14.4", "......11114.",
    "......5331..", "......13131.", "4..111133331",
    ".1553353211.", ".14533532...", ".13333421...",
    "..122221....", "..1.1.1.1...", ".1..1.1.1..."]

private def botArt : Sprite := makeSprite
  #[(0x0d, 0x22, 0x30), (0xff, 0xff, 0xff), (0x48, 0x25, 0x2a),
    (0x97, 0x49, 0x24), (0xd7, 0x7c, 0x36), (0xff, 0xac, 0x3a),
    (0xff, 0xe1, 0x83), (0x79, 0xfa, 0xa1), (0x14, 0x88, 0x5a)]
  ["......111111..11..", "....112312219881..", "...1222232988911..",
    "..12223333332221..", ".1223355454433221.", ".1235745745744321.",
    "123555544444444321", "123333333333333321", "122331111111133221",
    "123711111111117321", "123611111111116321", ".1236111111116321.",
    ".1223611111163221.", "..12236577663221..", "..12223566332221..",
    "...112223322211...", ".....11222211.....", ".......1111......."]

private def terrainDetail (k v : Nat) : Option Sprite :=
  match k with
  | 0 => if v == 2 then none else some wave
  | 1 => if v == 2 then none else some dune
  | 2 => if v ≥ 2 then none else if v == 0 then some grassA else some grassB
  | 3 => if v < 2 then some forest else if v < 4 then some shrubs else some fronds
  | 4 => some tree
  | 5 => some peak
  | 6 => some rock
  | 7 => some gold
  | _ => none

private def markPosition (pixel center : Nat) := (pixel * 2 + 1 : Nat) - ((2 * center : Nat) : Int)

private def drawBot (facing px py : Nat) (entity : Option Rgb) : Option Rgb :=
  let dx := markPosition px (bmpWidth / 2)
  let dy := markPosition py (bmpHeight / 2)
  let (forward, across) := match facing with
    | 0 => (-dy, dx.natAbs)
    | 1 => (dy, dx.natAbs)
    | 2 => (dx, dy.natAbs)
    | _ => (-dx, dy.natAbs)
  if forward ≥ 17 && forward + across ≤ 26 then
    if forward ≥ 19 && forward + across ≤ 24 then some (255, 255, 255) else some (10, 35, 48)
  else if entity.isSome then entity
  else if dx.natAbs < botArt.width && dy.natAbs < botArt.height then
    let ex := dx - (if facing == 2 then 2 else if facing == 3 then -2 else 0)
    let ey := dy - (if facing == 1 then 4 else 2)
    if (ex.natAbs == 3 || ex.natAbs == 5) && ey.natAbs ≤ 1 then some (141, 255, 202)
    else botArt.atPixel ((dx + botArt.width).toNat / 2) ((dy + botArt.height).toNat / 2)
  else none

private def tileSize : Nat := 12
private def marginX := (bmpWidth - columns * tileSize) / 2
private def marginY := (bmpHeight - rows * tileSize) / 2

private structure Target where
  x : Nat
  y : Nat
  edge : Bool

private def targetPosition (f : ServerFrame) (banner : Bool) : Option Target :=
  if f.gkind != 1 then none
  else
    let x := (f.gx - f.summary.x) * tileSize + bmpWidth / 2
    let y := (f.gy - f.summary.y) * tileSize + bmpHeight / 2
    let ex := min (bmpWidth - 8) (max 8 x.toNat)
    let ey := min (bmpHeight - 8) (max (if banner then 22 else 8) y.toNat)
    some ⟨ex, ey, x != (ex : Int) || y != (ey : Int)⟩

private def targetPixel (t : Target) (px py : Nat) : Option Rgb :=
  let dx := (t.x : Int) - px
  let dy := (t.y : Int) - py
  let goldInk : Rgb := (255, 222, 82)
  let edgeInk : Rgb := (48, 34, 17)
  if t.edge then
    let dist := dx.natAbs + dy.natAbs
    if dist > 7 then none else if dist == 7 || dist ≤ 2 then some edgeInk else some goldInk
  else
    let d := dx * dx + dy * dy
    if t.x == bmpWidth / 2 && t.y == bmpHeight / 2 then
      if d ≥ 81 && d < 121 then some goldInk
      else if d ≥ 64 && d < 144 then some edgeInk else none
    else if (d ≥ 27 && d < 49) || d < 4 then some goldInk
    else if (d ≥ 20 && d < 60) || d < 9 then some edgeInk else none

private def sightPixel (px py : Nat) : Option Rgb :=
  let x := (markPosition px (bmpWidth / 2)).natAbs
  let y := (markPosition py (bmpHeight / 2)).natAbs
  let edge := max x y
  let pos := min x y
  let r := 11 * tileSize
  if edge == r - 1 || edge == r + 1 then
    if pos > r - 14 || (edge == r + 1 && pos % 12 < 7) then some (146, 234, 255)
    else some (10, 36, 56)
  else none

private def entityPixel (extra x y : Nat) (center : Bool) : Option Rgb :=
  if extra == 0 then none
  else
    let food := extra % 2 == 1
    let deer := (extra / 2) % 2 == 1
    let split := center || (food && deer)
    if split then
      if food && x < 6 && y ≥ 6 then fruit.atPixel (2 * x) (2 * (y - 6))
      else if deer && x ≥ 6 && y < 6 then stag.atPixel (2 * (x - 6)) (2 * y)
      else none
    else if food then fruit.atPixel x y
    else if deer then stag.atPixel x y
    else none

private structure Tile where
  base : Rgb
  detail : Option Sprite := none
  visible : Bool := false
  extra : Nat := 0
  trail : Bool := false
  unknown : Bool := false
  coast : Nat := 0

private def sceneTiles (world : Option ((key : MapKey) × WorldMemory key))
    (f : ServerFrame) (trail : List FrameSummary) : Array Tile := Id.run do
  let left := f.summary.x - (columns / 2 : Nat)
  let top := f.summary.y - (rows / 2 : Nat)
  let side : Int := f.summary.side
  let mut paths := Array.replicate (rows * columns) false
  for s in trail do
    let x := s.x - left
    let y := s.y - top
    if 0 ≤ x && x < columns && 0 ≤ y && y < rows then
      paths := paths.setIfInBounds (y.toNat * columns + x.toNat) true
  let mut tiles : Array Tile := Array.emptyWithCapacity (rows * columns)
  for ty in [:rows] do
    let wy := top + (ty : Int)
    for tx in [:columns] do
      let wx := left + (tx : Int)
      let inWorld := 0 ≤ wx && wx < side && 0 ≤ wy && wy < side
      let idx := sensorIndex f.summary wx wy
      let extra := (idx.bind (f.tileExtra[·]?)).getD 0
      let tile : Tile := if !inWorld then { base := (0x24, 0x38, 0x47) }
        else match terrainAt world (some f) wx wy with
          | none => { base := (0x0a, 0x12, 0x1d), unknown := true }
          | some k =>
            let coast := if k == 0 then shoreline world (some f) side wx wy else 0
            { base := terrainRgb k, detail := terrainDetail k (tileVariant k wx wy), extra, coast }
      tiles := tiles.push { tile with visible := idx.isSome, trail := paths[tiles.size]?.getD false }
  return tiles

private def paintedTile (tile : Tile) (phase x y : Nat) : Rgb :=
  if tile.trail && 5 ≤ x && x ≤ 7 && 5 ≤ y && y ≤ 7 && (x == 6 || y == 6) then
    if x == 6 && y == 6 then (189, 244, 255) else (20, 55, 74)
  else if tile.unknown && x == 6 && y == 6 then (44, 62, 79)
  else
    let rim := (if y == 0 then 1 else if y == 11 then 2 else 0) +
      (if x == 0 then 8 else if x == 11 then 4 else 0)
    let base := if tile.coast &&& rim != 0 then (0xa4, 0xe3, 0xe5) else
      (tile.detail.bind (·.atPixel x y)).getD tile.base
    let (r,g,b) := nightTint phase base
    if tile.visible then (r, g, b)
    else ((r.toNat * 3 / 4 + 2).toUInt8, (g.toNat * 3 / 4 + 5).toUInt8, (b.toNat * 3 / 4 + 8).toUInt8)

private def scenePixel (tiles : Array Tile) (target : Option Target) (phase facing px py : Nat) : Rgb := Id.run do
  let x := px - marginX
  let y := py - marginY
  if px ≥ marginX && py ≥ marginY && x < columns * tileSize && y < rows * tileSize then
    let tx := x / tileSize
    let ty := y / tileSize
    if let some tile := tiles[ty * columns + tx]? then
      let col := x % tileSize
      let row := y % tileSize
      let center := tx == columns / 2 && ty == rows / 2
      let entity := entityPixel tile.extra col row center
      if let some rgb := drawBot facing px py entity then return rgb
      if let some rgb := target.bind (fun t => targetPixel t px py) then return rgb
      if let some rgb := sightPixel px py then return rgb
      return paintedTile tile phase col row
  return (10, 18, 29)

@[no_expose] def render (state : StageState) : ByteArray := Id.run do
  let rowBytes := bmpWidth * 3
  let pixelBytes := rowBytes * bmpHeight
  let fileSize := 54 + pixelBytes
  let mut out := ByteArray.emptyWithCapacity fileSize
  out := (out.push 0x42).push 0x4d
  out := pushU32LE out fileSize
  out := pushU32LE out 0
  out := pushU32LE out 54
  out := pushU32LE out 40
  out := pushU32LE out bmpWidth
  out := pushU32LE out bmpHeight
  out := pushU16LE out 1
  out := pushU16LE out 24
  out := pushU32LE out 0
  out := pushU32LE out pixelBytes
  out := pushU32LE out 2835
  out := pushU32LE out 2835
  out := pushU32LE out 0
  out := pushU32LE out 0
  match state with
  | .unavailable headline detail fault =>
    let headChars := headline.toList.toArray
    let detailChars := detail.toList.toArray
    for rowFromBottom in [:bmpHeight] do
      let py := bmpHeight - 1 - rowFromBottom
      for px in [:bmpWidth] do
        let (r, g, b) := unavailablePixel headChars detailChars fault px py
        out := ((out.push b).push g).push r
  | .available world f banner trail =>
    let tiles := sceneTiles world f trail
    let target := targetPosition f banner.isSome
    let phase : Nat :=
      if f.summary.dayLength > 0 then
        BrowserNat.dayPhase.eval (BrowserNat.dayArguments f.summary.worldStep f.summary.dayLength)
      else 0
    let bannerInfo := banner.map fun (text, fault) => (text.toList.toArray, fault)
    for rowFromBottom in [:bmpHeight] do
      let py := bmpHeight - 1 - rowFromBottom
      for px in [:bmpWidth] do
        let (r, g, b) := match bannerInfo with
          | some (bChars, bFault) =>
            if py < 14 then bannerPixel bChars bFault px py
            else scenePixel tiles target phase f.summary.facing px py
          | none => scenePixel tiles target phase f.summary.facing px py
        out := ((out.push b).push g).push r
  return out

theorem fromSnapshot_none_unavailable (snapshot : BroadcastSnapshot) (nowMonoMs : Nat)
    (hNone : snapshot.observer.latest = none) :
    ∃ h d f, fromSnapshot snapshot nowMonoMs = .unavailable h d f := by
  unfold fromSnapshot
  dsimp only
  rw [hNone]
  exact ⟨_, _, _, rfl⟩

private theorem sprites_wellFormed :
    grassA.width = 12 ∧ grassA.height = 12 ∧
    grassB.width = 12 ∧ grassB.height = 12 ∧
    wave.width = 12 ∧ wave.height = 12 ∧
    dune.width = 12 ∧ dune.height = 12 ∧
    forest.width = 12 ∧ forest.height = 12 ∧
    fronds.width = 12 ∧ fronds.height = 12 ∧
    shrubs.width = 12 ∧ shrubs.height = 12 ∧
    tree.width = 12 ∧ tree.height = 12 ∧
    rock.width = 12 ∧ rock.height = 12 ∧
    peak.width = 12 ∧ peak.height = 12 ∧
    gold.width = 12 ∧ gold.height = 12 ∧
    fruit.width = 12 ∧ fruit.height = 12 ∧
    stag.width = 12 ∧ stag.height = 12 ∧
    botArt.width = 18 ∧ botArt.height = 18 := by
  decide

end Acorn.Host.Viewer.StageBmp
