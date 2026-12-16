module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluZeroObsAdv
public import AcornVerif.V2.CsluRegimeShiftDefs

@[expose] public section

namespace AcornVerif.V2.CsluRegimeShift

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs

theorem cslu_rs_step3_fwd {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3) (obs3 : Array Binary32)
    (hObsZ : ∀ j, getB32 obs3 j = .zero) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let fwd3 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s3.cfg s3.mem obs3).val
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd3.1 i).Finite ∧
      0 ≤ numerical32 (getB32 fwd3.1 i) ∧
      numerical32 (getB32 fwd3.1 i) ≤ (106 / 100) * initGateUpper i + 1 / 100000 ∧
      numerical32 (getB32 fwd3.1 i) ≤ 1 ∧
      (getB32 fwd3.2.1 i).Finite ∧ |numerical32 (getB32 fwd3.2.1 i)| ≤ 101 / 1000 ∧
      (getB32 fwd3.2.2 i).Finite ∧
      |numerical32 (getB32 fwd3.2.2 i)| ≤ (160 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd3.2.2 i)| ≤ 105 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        -(82 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd3.2.2 i)) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hRec3 := recForward_zeroObs s3.cfg s3.mem obs3 (by rw [hSt3.inv.cfg_eq]; rfl) hObsZ
    hSt3.inv.bv_odd_zero hSt3.inv.hCur_odd_zero
  set fwd3 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s3.cfg s3.mem obs3).val
  intro i hi hEv
  have hR := hRec3.1 i hi
  change getB32 fwd3.1 i = _ ∧ getB32 fwd3.2.1 i = _ ∧ getB32 fwd3.2.2 i = _ at hR
  obtain ⟨hg, hv, hh⟩ := hR
  have hG0 := g0Val_bounds i hi hEv
  have hGP := unitAct32_props (admit32 (getB32 s3.mem.params.bg i))
  have hGS := sigmoid_shift_bounds i hi (getB32 s3.mem.params.bg i) (hSt3.bg i hi).1
    (d := 502 / 10000) (s := 106 / 100) (by norm_num) (by norm_num) exp_bound_502 (hSt3.bg i hi).2
  have hVUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s3.mem.params.bv i)
    (hSt3.bv i hi).1 (B := 1004 / 10000) (by norm_num)
    (by rw [one_mul]; exact (abs_le.mp (hSt3.bv i hi).2).2)
  have hVDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s3.mem.params.bv i)
    (hSt3.bv i hi).1 (B := 1004 / 10000) (by norm_num)
    (by linarith only [(abs_le.mp (hSt3.bv i hi).2).1])
  have hVB : |numerical32 (getB32 fwd3.2.1 i)| ≤ 101 / 1000 := by
    rw [hv, admit32_of_finite _ (hSt3.bv i hi).1, abs_le]
    constructor <;> linarith only [hVUp, hVDn]
  have hGF : (getB32 fwd3.1 i).Finite := by rw [hg]; exact hGP.1
  have hG0L : 0 ≤ numerical32 (getB32 fwd3.1 i) := by rw [hg]; exact hGP.2.1
  have hG1U : numerical32 (getB32 fwd3.1 i) ≤ 1 := by rw [hg]; exact hGP.2.2.1
  have hGHi : numerical32 (getB32 fwd3.1 i) ≤ (106 / 100) * initGateUpper i + 1 / 100000 := by
    rw [hg]; linarith only [hGS.2, hG0.2.1]
  have hVF : (getB32 fwd3.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
  have hHC := hSt3.hCur i hi hEv
  have hH2Le : |numerical32 (getB32 s3.mem.dyn.hCur i)| ≤ 1 := by
    have hIU := initGateUpper_le_half i hi
    linarith only [hHC.2.1, hIU]
  have hStp := (csluStep32_props (getB32 s3.mem.dyn.hCur i) (getB32 fwd3.1 i)
    (getB32 fwd3.2.1 i)).2.1 hHC.1 hGF hVF (abs_le.mp hH2Le).1 (abs_le.mp hH2Le).2
    hG0L hG1U (by linarith only [(abs_le.mp hVB).1]) (by linarith only [(abs_le.mp hVB).2])
  rw [← hg, ← hv] at hh
  have hE := abs_le.mp hStp.2.2; rw [← hh] at hE
  have hHA1 : |numerical32 (getB32 fwd3.2.2 i)| ≤ (160 / 1000) * initGateUpper i := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp (cast_abs_le_real hHC.2.1); push_cast at h1
    have h2 := abs_le.mp (cast_abs_le_real hVB); push_cast at h2
    have h3 : (numerical32 (getB32 fwd3.1 i) : ℝ) ≤ (106 / 100) * (initGateUpper i : ℝ) +
        1 / 100000 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hGHi; push_cast at h; exact h
    have h4 : (0 : ℝ) ≤ (numerical32 (getB32 fwd3.1 i) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG0L
    have h5 : (numerical32 (getB32 fwd3.1 i) : ℝ) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hG1U
    have hIU : (1 / 128 : ℝ) ≤ (initGateUpper i : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (initGateUpper_ge i hi); push_cast at h; exact h
    rw [abs_le]
    constructor <;> nlinarith only [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3, h4, h5, hIU]
  have hHA2 : |numerical32 (getB32 fwd3.2.2 i)| ≤ 105 / 1000 := by
    have hIU := initGateUpper_le_half i hi
    linarith only [hHA1, hIU]
  refine ⟨hGF, hG0L, hGHi, hG1U, hVF, hVB, hRec3.2.1 i, hHA1, hHA2, fun hWBig => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hBv3Lo, _, _⟩ := hSt3.bigW0 i hi hEv hWBig
  have hVLo : -(81 / 10000) ≤ s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd3.2.1 i) := by
    rw [hv, admit32_of_finite _ (hSt3.bv i hi).1]
    have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 wMem0 i)
      (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
      (getB32 s3.mem.params.bv i) (hSt3.bv i hi).1 (B := 8 / 1000) (by norm_num)
      (by rw [neg_mul]; dsimp only [wMem0, s0]; linarith only [hBv3Lo])
    rw [neg_mul] at hNeg; linarith only [hNeg]
  have hUp := csluStep32_signed_upper (-s0Sign a0 hit1 wMem0 i)
    (by rcases s0Sign_cases a0 hit1 wMem0 i with h | h <;> rw [h] <;> simp)
    (getB32 s3.mem.dyn.hCur i) (getB32 fwd3.1 i) (getB32 fwd3.2.1 i) hHC.1 hGF hVF hH2Le
    hG0L hG1U (hVB.trans (by norm_num)) (H := 81 / 10000) (V := 81 / 10000)
    (by linarith only [hHC.2.2]) (by linarith only [hVLo])
  rw [← hh] at hUp; linarith only [hUp]

theorem cslu_rs_step3_big4 {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s3 s4 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2} {td3 : Binary32}
    {fwd3 : Array Binary32 × Array Binary32 × Array Binary32}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3)
    (hTd3Bnd : (same = true → 97 / 100 ≤ numerical32 td3 ∧ numerical32 td3 ≤ 103 / 100) ∧
      (same = false → -(103 / 100) ≤ numerical32 td3 ∧ numerical32 td3 ≤ -(975 / 1000)))
    (hS3HCur : s4.mem.dyn.hCur = fwd3.2.2)
    (hS3Bv : s4.mem.params.bv = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
        binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
        pr3.base.pPre pr3.base.qPre pr3.base.action.val).val td3).val.params.bv)
    (hS3VBv : s4.mem.traces.vBv = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
        binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
        pr3.base.pPre pr3.base.qPre pr3.base.action.val).val td3).val.traces.vBv)
    (hJP3Val : ∀ i, i < 16 → numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
      Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
      s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
      pr3.base.action.val).val i) = numerical32 (getB32 s3.memHead.wMem (pr3.base.action.val * 16 +
        i)))
    (hRL3Out : ∀ i, i < 16 → i % 2 = 0 →
      let out := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.mem
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
          pr3.base.pPre pr3.base.qPre pr3.base.action.val).val td3).val
      (getB32 out.traces.vBv i).Finite ∧
      (0 ≤ numerical32 td3 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
          pr3.base.action.val).val i) →
        numerical32 (getB32 s3.mem.params.bv i) ≤ numerical32 (getB32 out.params.bv i)) ∧
      (numerical32 td3 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
          pr3.base.action.val).val i) ≤ 0 →
        numerical32 (getB32 out.params.bv i) ≤ numerical32 (getB32 s3.mem.params.bv i)) ∧
      (numerical32 td3 ≠ 0 →
        1 / 1000000 ≤ |numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
          Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
          s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
          pr3.base.action.val).val i) * numerical32 (getB32 s3.mem.traces.eBv i)| →
        let gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen td3).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
            Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32
              (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
                binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
                pr3.base.pPre pr3.base.qPre pr3.base.action.val).val i)).mul
              (Conversion.widen (getB32 s3.mem.traces.eBv i))))))))
        gp.Finite ∧
        |numerical32 gp - numerical32 td3 * numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
            Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
            s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
            pr3.base.action.val).val i) * numerical32 (getB32 s3.mem.traces.eBv i)| ≤ 1 / 1000000 ∧
        getB32 out.traces.vBv i = Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32
          (Acorn.Cslu.Config.forWire binaryProbeWireInterface) (getB32 s3.mem.traces.vBv i)
          (abs32 gp)) ∧
        (9 / 10 ≤ |numerical32 td3| ∧
          (∀ j, j < 16 → j % 2 = 0 → |numerical32 (getB32 s3.mem.traces.eBg j)| ≤ 1 / 10) ∧
          (∀ j, j < 16 → j % 2 = 0 → numerical32 (getB32 s3.mem.traces.eBv j) ≤ 2) →
          |numerical32 (getB32 out.params.bv i) - (numerical32 (getB32 s3.mem.params.bv i) +
            numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
              binaryProbeWireInterface) gp (getB32 out.traces.vBv i)))| ≤ 1 / 100000)))
    (hFwd3Big : ∀ i, i < 16 → i % 2 = 0 →
      let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
      1 / 100 ≤ |numerical32 (getB32 s0.memHead.wMem (a0.val * 16 + i))| →
      -(82 / 10000) ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd3.2.2 i)) :
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let wMem0 := s0.memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
      let s := s0Sign a0 hit1 wMem0 i
      1 / 100 ≤ |w0| →
      -(82 / 10000) ≤ s * numerical32 (getB32 s4.mem.dyn.hCur i) ∧
      (same = true → -(8 / 1000) ≤ s * numerical32 (getB32 s4.mem.params.bv i)) ∧
      (same = false → s * numerical32 (getB32 s4.mem.params.bv i) ≤ 2 / 1000) := by
  intro s0 wMem0 i hi hEv w0 s hWBig
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  obtain ⟨gp1, v2, hGp1F, hV2F, hGp1Sgn, hGp1Close, hV2E, hV3Le, hBv3Lo, hBv3T, hBv3F⟩ :=
    hSt3.bigW0 i hi hEv hWBig
  have hL3 := hRL3Out i hi hEv
  have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
  have hG0 := g0Val_bounds i hi hEv
  have hJ3 : numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl
      s3.cross.gateWMem pr3.base.pPre pr3.base.qPre pr3.base.action.val).val i) =
      numerical32 (getB32 wMem0 (a2.val * 16 + i)) := by
    rw [hJP3Val i hi, hSt3.wMemEq, hSt3.prAct]
  refine ⟨by rw [hS3HCur]; exact hFwd3Big i hi hEv hWBig, fun hS => ?_, fun hS => ?_⟩
  · have hTdPos : 97 / 100 ≤ numerical32 td3 := (hTd3Bnd.1 hS).1
    have hSJPos : 0 ≤ s * numerical32 (getB32 wMem0 (a2.val * 16 + i)) := by
      linarith only [hW.2.2.2.2.2.2.1, hWBig]
    rw [hS3Bv]
    dsimp only [s] at hSJPos hBv3Lo ⊢
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (rw [hSC] at hSJPos hBv3Lo ⊢; simp only [one_mul, neg_mul] at hSJPos hBv3Lo ⊢)
    · exact hBv3Lo.trans (hL3.2.1 (by rw [hJ3]; nlinarith only [hTdPos, hSJPos]))
    · have hSt := hL3.2.2.1 (by rw [hJ3]; nlinarith only [hTdPos, hSJPos])
      exact hBv3Lo.trans (neg_le_neg hSt)
  · have hTdNeg := hTd3Bnd.2 hS
    have hTdNe0 : numerical32 td3 ≠ 0 := by linarith only [hTdNeg.2]
    have hE3 := hSt3.eBv i hi hEv
    have hWA2Ge : |w0| - 1 / 100000 ≤ |numerical32 (getB32 wMem0 (a2.val * 16 + i))| := by
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (have h1 := hW.2.2.2.2.2.2.1; rw [hSC] at h1; simp only [one_mul, neg_mul] at h1)
      · exact h1.trans (le_abs_self _)
      · exact h1.trans (neg_le_abs _)
    have hPh3Big : 1 / 1000000 ≤ |numerical32 (getB32 (Acorn.Cslu.computeJPrevCosted
        Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        s3.memHead.wMem s3.head.wNl s3.cross.gateWMem pr3.base.pPre pr3.base.qPre
        pr3.base.action.val).val i) * numerical32 (getB32 s3.mem.traces.eBv i)| := by
      rw [hJ3, abs_mul, abs_of_nonneg hE3.2.1]
      nlinarith only [hWA2Ge, hE3.2.2.1, hWBig, hG0.1]
    obtain ⟨hGp3F, hGp3E, hV4Eq, hBv4Close⟩ := hL3.2.2.2 hTdNe0 hPh3Big
    set gp3 := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
      ((Conversion.widen td3).mul (Conversion.widen (Acorn.Cslu.admitCsluOp
        Acorn.Cslu.defaultCsluOps (Conversion.narrow ((Conversion.widen (getB32
        (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) s3.memHead.wMem s3.head.wNl s3.cross.gateWMem
          pr3.base.pPre pr3.base.qPre pr3.base.action.val).val i)).mul
        (Conversion.widen (getB32 s3.mem.traces.eBv i))))))))
    clear_value gp3
    rw [hJ3] at hGp3E
    have hGp3Sgn : s * numerical32 gp3 ≤ -((975 / 1000) * (|w0| - 1 / 100000) *
        ((174 / 100) * g0Val i - 5 / 100000)) + 1 / 1000000 := by
      have h1 := abs_le.mp hGp3E
      have hSW : |w0| - 1 / 100000 ≤ s * numerical32 (getB32 wMem0 (a2.val * 16 + i)) :=
        hW.2.2.2.2.2.2.1
      have hProd1 : ((975 / 1000 : ℚ) * (|w0| - 1 / 100000)) *
          ((174 / 100) * g0Val i - 5 / 100000) ≤
          ((-numerical32 td3) * (s * numerical32 (getB32 wMem0 (a2.val * 16 + i)))) *
            numerical32 (getB32 s3.mem.traces.eBv i) := by
        have hA : (975 / 1000 : ℚ) * (|w0| - 1 / 100000) ≤
            (-numerical32 td3) * (s * numerical32 (getB32 wMem0 (a2.val * 16 + i))) :=
          mul_le_mul (by linarith only [hTdNeg.2]) hSW (by linarith only [hWBig])
            (by linarith only [hTdNeg.2])
        exact mul_le_mul hA hE3.2.2.1 (by linarith only [hG0.1])
          (by nlinarith only [hTdNeg.2, hSW, hWBig])
      dsimp only [s] at hProd1 ⊢
      rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
        (rw [hSC] at hProd1 ⊢; simp only [one_mul, neg_mul] at hProd1 ⊢
         linarith only [h1.1, h1.2, hProd1])
    have hGp1Up : |numerical32 gp1| ≤ |w0| * g0Val i + 3 / 1000000 := by
      have h1 := abs_le.mp hGp1Close
      have hR1 : |(if hit1 then (1 : ℚ) else -1)| = 1 := by cases hit1 <;> norm_num
      have hP : |(if hit1 then (1 : ℚ) else -1) * w0 * g0Val i| = |w0| * g0Val i := by
        rw [abs_mul, abs_mul, hR1, one_mul, abs_of_nonneg (by linarith only [hG0.1] : 0 ≤ g0Val i)]
      have hP' := abs_le.mp (le_of_eq hP)
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
    have hGp3Neg : s * numerical32 gp3 ≤ 0 := by nlinarith only [hGp3Sgn, hWBig, hG0.1]
    have hGp1Le3 : |numerical32 gp1| ≤ |numerical32 gp3| := by
      have h3Ge : (975 / 1000) * (|w0| - 1 / 100000) * ((174 / 100) * g0Val i - 5 / 100000) -
          1 / 1000000 ≤ |numerical32 gp3| := by
        dsimp only [s] at hGp3Sgn hGp3Neg
        rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
          (rw [hSC] at hGp3Sgn hGp3Neg; simp only [one_mul, neg_mul] at hGp3Sgn hGp3Neg)
        · rw [abs_of_nonpos hGp3Neg]; linarith only [hGp3Sgn]
        · rw [abs_of_nonneg (by linarith only [hGp3Neg] : 0 ≤ numerical32 gp3)]
          linarith only [hGp3Sgn]
      nlinarith only [hGp1Up, h3Ge, hWBig, hG0.1]
    have hGp1B1 : |numerical32 gp1| ≤ 1 := by
      nlinarith only [hGp1Up, hW.2.2.1, hG0.1, hG0.2.2, abs_nonneg w0]
    have hGp3B1 : |numerical32 gp3| ≤ 1 := by
      have h1 := abs_le.mp hGp3E
      have hWA2Le : |numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤ 885 / 10000 := by
        cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
        · exact hW.2.2.2.1
        · exact hW.2.2.1
      have hP : |numerical32 td3 * numerical32 (getB32 wMem0 (a2.val * 16 + i)) *
          numerical32 (getB32 s3.mem.traces.eBv i)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hE3.2.1]
        have hT : |numerical32 td3| ≤ 103 / 100 := by
          rw [abs_le]; constructor <;> linarith only [hTdNeg.1, hTdNeg.2]
        have hP1 : |numerical32 td3| * |numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
            (103 / 100) * (885 / 10000) :=
          mul_le_mul hT hWA2Le (abs_nonneg _) (by norm_num)
        have hEUp : numerical32 (getB32 s3.mem.traces.eBv i) ≤ 2 := by
          linarith only [hE3.2.2.2, hG0.2.2]
        exact (mul_le_mul hP1 hEUp hE3.2.1 (by norm_num)).trans (by norm_num)
      have hP' := abs_le.mp hP
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
    have hV4F : (getB32 s4.mem.traces.vBv i).Finite := by rw [hS3VBv]; exact hL3.1
    have hV4Val : numerical32 (getB32 s4.mem.traces.vBv i) = |numerical32 gp3| := by
      rw [hS3VBv, hV4Eq]
      have hP := slotScaleUpdate32_props (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s3.mem.traces.vBv i) (abs32 gp3)
      rw [(admitNonneg32_props _).2.2.2 hP.1 hP.2.1]
      have hU := slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire binaryProbeWireInterface)
        (getB32 s3.mem.traces.vBv i) (abs32 gp3)
        (by change defaultLambdaV.Finite; decide)
        (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
        (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
        (by change defaultEpsSlot.Finite; decide)
        (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
        (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
        (hSt3.vBv i hi hEv).1 (hSt3.vBv i hi hEv).2.1 (hSt3.vBv i hi hEv).2.2
        (abs32_finite_and_val gp3 hGp3F).1
        (by rw [(abs32_finite_and_val gp3 hGp3F).2]; exact abs_nonneg _)
        (by rw [(abs32_finite_and_val gp3 hGp3F).2]; exact hGp3B1.trans (by norm_num))
      rw [(abs32_finite_and_val gp3 hGp3F).2, max_eq_right (hV3Le.trans hGp1Le3)] at hU
      exact le_antisymm hU.2.1 hU.1
    have hBv4C := hBv4Close ⟨by rw [abs_of_nonpos (by linarith only [hTdNeg.2])]
                                linarith only [hTdNeg.2],
      fun j hj hJEv => (hSt3.eBg j hj hJEv).2.trans (by norm_num),
      fun j hj hJEv => by
        linarith only [(hSt3.eBv j hj hJEv).2.2.2, (g0Val_bounds j hj hJEv).2.2]⟩
    have hCan := (slotNormStep32_cancel_and_small binaryProbeWireInterface).1 s
      (s0Sign_cases a0 hit1 wMem0 i) gp1 gp3 v2 (getB32 s4.mem.traces.vBv i) hGp1F hGp1B1
      hGp3F hGp3B1 hV2F hV2E hV4F hV4Val hGp1Le3 hGp1Sgn hGp3Neg
    have hBv3Top : s * numerical32 (getB32 s3.mem.params.bv i) ≤
        s * numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire
          binaryProbeWireInterface) gp1 v2) + 13 / 10000 := by
      cases hH : hit1
      · exact hBv3F hH
      · linarith only [hBv3T hH]
    rw [hS3Bv]
    rw [← hS3VBv] at hBv4C
    have h4 := abs_le.mp hBv4C
    dsimp only [s] at hCan hBv3Top ⊢
    rcases s0Sign_cases a0 hit1 wMem0 i with hSC | hSC <;>
      (rw [hSC] at hCan hBv3Top ⊢; simp only [one_mul, neg_mul] at hCan hBv3Top ⊢
       linarith only [hCan, hBv3Top, h4.1, h4.2])

end AcornVerif.V2.CsluRegimeShift
