module

public import AcornPrimitives.Or3WfPart2
public import AcornVerif.Or2WellFormed
public import AcornVerif.CsluWellFormed

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

theorem or3_idle_lt16 (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (action : Nat)
    (hWf : Or3WellFormed w st) (hLt : st.fifo.stepIdx.toNat < or3MinEvalSeen) :
    let pre := (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val
    let post := (or3PostStepCosted (Or3Config.forWire w) pre.state pre.qVals mask cur.curScal
      pre.planActive pre.curNode action).val
    st.disc.ctrlChans.size = 0 ∧
    st.disc.activeSetHash = 0 ∧
    pre.state.disc.ctrlChans.size = 0 ∧
    pre.state.disc.activeSetHash = 0 ∧
    pre.planActive = false ∧
    pre.qVals = qMf ∧
    pre.state.nodes = st.nodes ∧
    pre.state.edges = st.edges ∧
    pre.state.fifo = st.fifo ∧
    pre.state.nodes.compositeControllable = false ∧
    pre.state.fifo.hasPrevNode = false ∧
    post.nodes = st.nodes ∧
    post.edges = st.edges := by
  have hPre := or3PrePlan_preserves_wf w st chan prevToks cur hasPrev pa rewNorm qMf hWf
  have hIdle := hPre.2.2.2.2.2.2 hLt
  have hPost := or3PostStep_nodes_edges_eq (Or3Config.forWire w)
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.state
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.qVals
    mask cur.curScal
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.planActive
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.curNode
    action
  exact ⟨hWf.discWf.ctrlChansIdle (Nat.le_of_lt hLt),
    hWf.discWf.activeHashIdle (Nat.le_of_lt hLt),
    hIdle.1, hIdle.2.1, hIdle.2.2.1, hIdle.2.2.2.1,
    hIdle.2.2.2.2.1, hIdle.2.2.2.2.2.1, hIdle.2.2.2.2.2.2.1,
    hIdle.2.2.2.2.2.2.2.1, hIdle.2.2.2.2.2.2.2.2,
    hPost.1.trans hIdle.2.2.2.2.1, hPost.2.trans hIdle.2.2.2.2.2.1⟩

structure CsluOr2Or3WellFormed (w : Acorn.Wire.WireInterface) (s : CsluOr2Or3State w) : Prop where
  csluWf : Acorn.Cslu.WellFormedState w s.cslu
  or2Wf : Acorn.Or2.Or2WellFormed w s.or2
  or3Wf : Acorn.Or3.Or3WellFormed w s.or3

theorem CsluOr2Or3WellFormed.csluCfg {w : Acorn.Wire.WireInterface} {s : CsluOr2Or3State w}
    (h : CsluOr2Or3WellFormed w s) : s.cslu.cfg = Acorn.Cslu.Config.forWire w :=
  h.csluWf.cfgEq

private theorem csluCostedBind_val {α β σ : Type} (first : CostedWith σ α)
    (next : α → CostedWith σ β) : (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]; exact CostedWith.bind_val first next

private theorem csluSetU32_size (arr : Array UInt32) (idx : Nat) (v : UInt32) :
    (Acorn.Cslu.setU32 arr idx v).size = arr.size := by
  unfold Acorn.Cslu.setU32; split <;> simp

private theorem csluSetBool_size (arr : Array Bool) (idx : Nat) (v : Bool) :
    (Acorn.Cslu.setBool arr idx v).size = arr.size := by
  unfold Acorn.Cslu.setBool; split <;> simp

private theorem csluSetNat_size (arr : Array Nat) (idx : Nat) (v : Nat) :
    (setNat arr idx v).size = arr.size := by
  unfold setNat; split <;> simp

private theorem csluNonnegFinite_iff_lt_posInf (x : Binary32) :
    NonnegFinite x ↔ x.bits.toNat < 0x7f800000 := by
  rw [nonnegFinite_iff_bits_lt, UInt32.lt_iff_toNat_lt]
  rfl

private theorem csluAbs32_finite (x : Binary32) (hx : x.Finite) : (abs32 x).Finite := by
  have hMag : (abs32 x).magnitude = x.magnitude := by
    unfold abs32 Binary32.magnitude
    have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_and, BitVec.and_assoc]
    rw [hAnd]
  unfold Binary32.Finite at hx ⊢
  rwa [hMag]

private theorem csluAbs32_not_negative (x : Binary32) : ¬ (abs32 x).Negative := by
  unfold abs32 Binary32.Negative
  rw [UInt32.toNat_and]
  have hlt : x.bits.toNat &&& (0x7fffffff : UInt32).toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem csluAbs32_nonnegFinite (x : Binary32) (hx : x.Finite) : NonnegFinite (abs32 x) :=
  ⟨csluAbs32_finite x hx, csluAbs32_not_negative x⟩

private def CsluUnpackedNonneg : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ _ _ => True
  | .infinity .positive => True
  | _ => False

private def CsluUnpackedNonnegFin : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ e _ => (e + 127 + 23).toNat < 255
  | _ => False

private theorem csluRoundWithAccuracy_pos_nonneg (spec : Float.Model.Format) (m : Nat) (e : Int)
    (acc : Float.Model.UnpackedFloat.Accuracy) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.roundWithAccuracy spec .positive m e acc) := by
  unfold Float.Model.UnpackedFloat.roundWithAccuracy; dsimp only; split <;> trivial

private theorem csluPackComponents_pos_lt (ee : BitVec 8) (mm : BitVec 23) (hee : ee.toNat < 255) :
    (Float.Model.UnpackedFloat.packComponents Float.Model.Format.binary32 .positive ee mm).toNat <
      0x7f800000 := by
  change (0#1 ++ ee ++ mm).toNat < 0x7f800000
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hmm : mm.toNat < 2 ^ 23 := mm.isLt
  rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_or, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hmm]
  omega

private theorem csluPack_nonneg_le_posInf (u : Float.Model.UnpackedFloat)
    (hu : CsluUnpackedNonneg u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat ≤ 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity s => cases s with | negative => cases hu | positive => decide
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold Float.Model.UnpackedFloat.pack; dsimp only
      split
      · decide
      · rename_i hNotOv
        split
        · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
              (e + ↑Float.Model.Format.binary32.exponentBias +
                ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
            change (e + 127 + 23).toNat % 256 < 255
            change ¬ 256 ≤ (e + 127 + 23).toNat + 1 at hNotOv
            omega
          exact Nat.le_of_lt (csluPackComponents_pos_lt _ _ hee)
        · exact Nat.le_of_lt (csluPackComponents_pos_lt _ _ (by decide))

private theorem csluUnpack_of_le_posInf (b : BitVec 32) (hb : b.toNat ≤ 0x7f800000) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos]
  split
  · rename_i hExp
    have hExpNat : b.toNat / 2 ^ 23 % 256 = 255 := by
      have h := congrArg BitVec.toNat hExp; change (b.toNat >>> 23) % 256 = 255 at h
      rwa [Nat.shiftRight_eq_div_pow] at h
    have hMant : Float.Model.UnpackedFloat.unpackMantissa (spec := Float.Model.Format.binary32) b = 0#23 := by
      apply BitVec.eq_of_toNat_eq; change b.toNat % 2 ^ 23 = 0; omega
    rw [ite_eq_left hMant]; trivial
  · split
    · split <;> trivial
    · trivial

private theorem csluPack_nonnegFin_lt_posInf (u : Float.Model.UnpackedFloat)
    (hu : CsluUnpackedNonnegFin u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat < 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity _ => cases hu
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold CsluUnpackedNonnegFin at hu
      have hNotOv : ¬ 2 ^ Float.Model.Format.binary32.exponentBits ≤
          (e + ↑Float.Model.Format.binary32.exponentBias +
            ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 := by
        change ¬ 256 ≤ (e + 127 + 23).toNat + 1; omega
      unfold Float.Model.UnpackedFloat.pack; dsimp only; rw [ite_eq_right hNotOv]
      split
      · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
            (e + ↑Float.Model.Format.binary32.exponentBias +
              ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
          change (e + 127 + 23).toNat % 256 < 255; omega
        exact csluPackComponents_pos_lt _ _ hee
      · exact csluPackComponents_pos_lt _ _ (by decide)

private theorem csluUnpack_of_lt_posInf (b : BitVec 32) (hb : b.toNat < 0x7f800000) :
    CsluUnpackedNonnegFin (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  have hExpLt : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat < 255 := by
    change (b.toNat >>> 23) % 256 < 255; rw [Nat.shiftRight_eq_div_pow]; omega
  have hExpNe : Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b ≠
      -1#Float.Model.Format.binary32.exponentBits := by
    intro hExp; have h := congrArg BitVec.toNat hExp
    change (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 255 at h
    omega
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos, ite_eq_right hExpNe]
  split
  · rename_i hExpZero
    split
    · trivial
    · unfold CsluUnpackedNonnegFin
      have h0 : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 0 := by
        rw [hExpZero]; rfl
      change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
        (127 + 23) + 1 + 127 + 23).toNat < 255
      rw [h0]; decide
  · unfold CsluUnpackedNonnegFin
    change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
      (127 + 23) + 127 + 23).toNat < 255
    omega

private theorem csluUnpacked_mul_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : CsluUnpackedNonnegFin u₁) (h₂ : CsluUnpackedNonnegFin u₂) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.mul Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity _ => cases h₁
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ _ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          exact csluRoundWithAccuracy_pos_nonneg Float.Model.Format.binary32 (m₁ * m₂) (e₁ + e₂) .exact

private theorem csluDecreaseExponent_fst_pos (m : Nat) (e target : Int) (hm : 0 < m) :
    0 < (Float.Model.UnpackedFloat.decreaseExponent m e target).1 := by
  unfold Float.Model.UnpackedFloat.decreaseExponent; dsimp only; rw [Nat.shiftLeft_eq]
  exact Nat.mul_pos hm (Nat.two_pow_pos _)

private theorem csluUnpacked_add_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : CsluUnpackedNonneg u₁) (h₂ : CsluUnpackedNonneg u₂) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.add Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          unfold Float.Model.UnpackedFloat.add; dsimp only
          have hp1 := csluDecreaseExponent_fst_pos m₁ e₁ (min e₁ e₂) hm₁
          have hp2 := csluDecreaseExponent_fst_pos m₂ e₂ (min e₁ e₂) hm₂
          have hSumPos : 0 <
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1 := by
            simp only [Float.Model.UnpackedFloat.Sign.apply]; omega
          have hCmp : compare
              (Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1) 0 = .gt :=
            Int.compare_eq_gt.mpr hSumPos
          unfold Float.Model.UnpackedFloat.normalize
          rw [hCmp]
          exact csluRoundWithAccuracy_pos_nonneg Float.Model.Format.binary32 _ _ .exact

private theorem csluBinary32_mul_le_posInf (a b : Binary32) (ha : NonnegFinite a)
    (hb : NonnegFinite b) : (a.mul b).bits.toNat ≤ 0x7f800000 := by
  have haLt : a.bits.toBitVec.toNat < 0x7f800000 := (csluNonnegFinite_iff_lt_posInf a).mp ha
  have hbLt : b.bits.toBitVec.toNat < 0x7f800000 := (csluNonnegFinite_iff_lt_posInf b).mp hb
  have hpA := csluPack_nonnegFin_lt_posInf _ (csluUnpack_of_lt_posInf a.bits.toBitVec haLt)
  have hpB := csluPack_nonnegFin_lt_posInf _ (csluUnpack_of_lt_posInf b.bits.toBitVec hbLt)
  exact csluPack_nonneg_le_posInf _
    (csluUnpacked_mul_nonneg _ _ (csluUnpack_of_lt_posInf _ hpA) (csluUnpack_of_lt_posInf _ hpB))

private theorem csluBinary32_add_le_posInf (a b : Binary32)
    (ha : a.bits.toNat ≤ 0x7f800000) (hb : b.bits.toNat ≤ 0x7f800000) :
    (a.add b).bits.toNat ≤ 0x7f800000 := by
  have hpA := csluPack_nonneg_le_posInf _ (csluUnpack_of_le_posInf a.bits.toBitVec ha)
  have hpB := csluPack_nonneg_le_posInf _ (csluUnpack_of_le_posInf b.bits.toBitVec hb)
  exact csluPack_nonneg_le_posInf _
    (csluUnpacked_add_nonneg _ _ (csluUnpack_of_le_posInf _ hpA) (csluUnpack_of_le_posInf _ hpB))

private theorem csluAdmitOp_default_nonnegFinite_of_le_posInf (x : Binary32)
    (hx : x.bits.toNat ≤ 0x7f800000) : NonnegFinite (admitOp defaultR2A2CapOps x) := by
  unfold admitOp defaultR2A2CapOps admitWord32; dsimp only
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    have hFin := (isFiniteBits32_iff_or2 x).mp h
    unfold Binary32.Finite Binary32.magnitude at hFin
    rw [UInt32.toNat_and] at hFin
    have hMod : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = x.bits.toNat % 2 ^ 31 :=
      Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
    rw [hMod] at hFin
    exact (csluNonnegFinite_iff_lt_posInf x).mpr (by omega)
  · rw [ite_eq_right h]; exact Acorn.Cslu.zero_nonnegFinite

private theorem csluMaxEmaUpdate_nonnegFinite (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (lv om vOld mag : Binary32)
    (hlv : NonnegFinite lv) (hom : NonnegFinite om) (hv : NonnegFinite vOld) :
    NonnegFinite (maxEmaUpdate ops lv om vOld mag) := by
  have hm : NonnegFinite (abs32 (admitOp ops mag)) := by
    rw [hAdmit]; exact csluAbs32_nonnegFinite _ (Acorn.Cslu.admit32_finite mag)
  have hvOld : NonnegFinite (admitOp ops vOld) := by
    rw [hAdmit]
    exact csluAdmitOp_default_nonnegFinite_of_le_posInf vOld
      (Nat.le_of_lt ((csluNonnegFinite_iff_lt_posInf vOld).mp hv))
  have h1 := csluBinary32_mul_le_posInf om _ hom hvOld
  have h2 := csluBinary32_mul_le_posInf lv _ hlv hm
  have hDec : NonnegFinite (admitOp ops ((om.mul (admitOp ops vOld)).add
      (lv.mul (abs32 (admitOp ops mag))))) := by
    rw [hAdmit]
    exact csluAdmitOp_default_nonnegFinite_of_le_posInf _ (csluBinary32_add_le_posInf _ _ h1 h2)
  unfold maxEmaUpdate; dsimp only; split
  · exact hm
  · exact hDec

private theorem csluDefaultLambdaV_nn : NonnegFinite defaultLambdaV := ⟨by decide, by decide⟩
private theorem csluDefaultOneMinusLambdaV_nn : NonnegFinite defaultOneMinusLambdaV :=
  ⟨by decide, by decide⟩

private theorem csluApplyRewNorm_nonnegFinite_gen (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (cfg : Acorn.R2A2Cap.Config)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (sigmaR rew : Binary32) (hSig : NonnegFinite sigmaR) :
    NonnegFinite (applyRewNorm ops cfg sigmaR rew).1 := by
  unfold applyRewNorm; dsimp only; split
  · exact hSig
  · exact csluMaxEmaUpdate_nonnegFinite ops hAdmit _ _ _ _ hlv hom hSig

private theorem csluAdmitOp_r2a2For_cfg (cfg : Acorn.Cslu.Config) (x : Binary32) :
    admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) x =
      admitOp defaultR2A2CapOps x := rfl

private theorem csluApplyRewNorm_nonnegFinite (w : Acorn.Wire.WireInterface)
    (sigmaR rew : Binary32) (hSig : NonnegFinite sigmaR) :
    NonnegFinite
      (applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg sigmaR rew).1 :=
  csluApplyRewNorm_nonnegFinite_gen _ (csluAdmitOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w)) _
    csluDefaultLambdaV_nn csluDefaultOneMinusLambdaV_nn sigmaR rew hSig

private theorem csluComputeDb_nonnegFinite_gen (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (cfg : Acorn.R2A2Cap.Config)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (td xi hi vOld : Binary32) (hv : NonnegFinite vOld) :
    NonnegFinite (computeDb ops cfg td xi hi vOld).1 := by
  unfold computeDb; dsimp only; split
  · exact hv
  · exact csluMaxEmaUpdate_nonnegFinite ops hAdmit _ _ _ _ hlv hom hv

private theorem csluComputeDb_nonnegFinite (w : Acorn.Wire.WireInterface)
    (td xi hi vOld : Binary32) (hv : NonnegFinite vOld) :
    NonnegFinite
      (computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg td xi hi vOld).1 :=
  csluComputeDb_nonnegFinite_gen _ (csluAdmitOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w)) _
    csluDefaultLambdaV_nn csluDefaultOneMinusLambdaV_nn td xi hi vOld hv

private theorem csluUpdateBeta32_lin_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaLinRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .linear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxLin_eq]
  exact Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))

private theorem csluUpdateBeta32_nl_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaNlRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .nonlinear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only
  change r2a2CapBetaLinRange.Contains
    (((admit32 b).add (admit32 db)).saturate defaultBetaMin (Portable.ln defaultEtaLin))
  rw [← r2a2CapBetaMaxLin_eq]
  exact Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))

private theorem csluUpdateBeta32_bias_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaBiasRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxBias_eq]
  exact Interval32.saturate_contains r2a2CapBetaBiasRange ((admit32 b).add (admit32 db))

private theorem csluSaturate_weight_finite (w : Acorn.Wire.WireInterface) (x : Binary32) :
    (x.saturate (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound).Finite := by
  unfold Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  exact (Interval32.saturate_contains iv x).1

private theorem csluBiasTransfer32_finite (w : Acorn.Wire.WireInterface) (wb fm wu : Binary32) :
    (biasTransfer32 (Acorn.Cslu.Config.forWire w).baseCfg wb fm wu).Finite := by
  unfold biasTransfer32 Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains _).1

private theorem csluUnifWeight_default_finite (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) :
    (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale rng).1.Finite := by
  unfold Acorn.Cslu.unifWeight; exact Acorn.Cslu.admitCsluOp_default_finite _

private theorem csluUpdateBetaOp_r2a2For_cfg (cfg : Acorn.Cslu.Config)
    (bCfg : Acorn.R2A2Cap.Config) (b : Block) (β dβ : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bCfg b β dβ =
      updateBeta32 bCfg b β dβ := rfl

private theorem csluUpdateBetaOp_r2a2For (w : Acorn.Wire.WireInterface) (b : Block) (β dβ : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg b β dβ =
      updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg b β dβ :=
  csluUpdateBetaOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w) (Acorn.Cslu.Config.forWire w).baseCfg b β dβ

private theorem csluRecForward_wf (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs : Array Binary32) (hMem : cfg.memUnits = Acorn.Cslu.csluMemUnits) :
    let r := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg rec obs).val
    r.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold Acorn.Cslu.recForwardCosted; dsimp only
  have hUnit : ∀ i,
      let u := (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val
      u.1.Finite ∧ u.2.1.Finite ∧ u.2.2.Finite := by
    intro i; unfold Acorn.Cslu.recForwardUnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    have hAct : ∀ k x, (Acorn.Cslu.defaultCsluOps.unitAct k x).Finite := fun k x => by
      change (Acorn.Cslu.unitAct32 k x).Finite
      unfold Acorn.Cslu.unitAct32; cases k <;> exact Acorn.Cslu.admit32_finite _
    have hStep : ∀ h g v, (Acorn.Cslu.defaultCsluOps.csluStep h g v).Finite := fun h g v => by
      change (Acorn.Cslu.csluStep32 h g v).Finite
      unfold Acorn.Cslu.csluStep32; exact Acorn.Cslu.admit32_finite _
    exact ⟨hAct _ _, hAct _ _, hStep _ _ _⟩
  rw [← hMem]
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    cfg.memUnits 0 (Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits)
    (fun (gs, vs, hs) i =>
      CostedWith.bind (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i)
        fun (g, v, hNew) =>
          CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNew))
    ⟨rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits, rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits,
      rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [csluCostedBind_val, CostedWith.op_val]
      obtain ⟨u1, u2, u3⟩ := hUnit k
      exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
        by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
        by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem csluSparseUnit32_finite (k : UnitKind) (p q : Binary32) :
    (sparseUnit32 k p q).Finite := by
  unfold sparseUnit32; cases k <;> exact Acorn.Cslu.admit32_finite _

private theorem csluForwardBank_wf {w : Acorn.Wire.WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32) (hBank : state.cfg.baseCfg.bankSize = Acorn.Cslu.csluBankSize) :
    let r := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state obs hNext).val
    r.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold Acorn.Cslu.forwardBankCsluCosted; dsimp only
  have hP0 : ∀ u,
      let r := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse obs u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold Acorn.Cslu.forwardPool0UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    exact ⟨csluSparseUnit32_finite _ _ _, Acorn.Cslu.admitCsluOp_default_finite _,
      Acorn.Cslu.admitCsluOp_default_finite _⟩
  have hP1 : ∀ u,
      let r := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
        state.cross obs hNext u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold Acorn.Cslu.forwardPool1UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    exact ⟨csluSparseUnit32_finite _ _ _, Acorn.Cslu.admitCsluOp_default_finite _,
      Acorn.Cslu.admitCsluOp_default_finite _⟩
  rw [← hBank]
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    state.cfg.baseCfg.bankSize 0
    (Array.mkEmpty state.cfg.baseCfg.bankSize, Array.mkEmpty state.cfg.baseCfg.bankSize,
      Array.mkEmpty state.cfg.baseCfg.bankSize)
    (fun (fs, ps, qs) u =>
      CostedWith.bind
        (CostedWith.ite (decide (u < state.cfg.baseCfg.bankSize / 2))
          (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse obs u)
          (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
            state.cross obs hNext u))
        fun (f, p, q) =>
          CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q))
    ⟨rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize,
      rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize,
      rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [csluCostedBind_val, CostedWith.ite_val, CostedWith.op_val]
      split
      · obtain ⟨u1, u2, u3⟩ := hP0 k
        exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
          by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
          by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
      · obtain ⟨u1, u2, u3⟩ := hP1 k
        exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
          by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
          by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem csluEvalQValues_wf {w : Acorn.Wire.WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs feats hNext : Array Binary32) :
    let q := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps state obs feats hNext).val
    q.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite q := by
  unfold Acorn.Cslu.evalQValuesCsluCosted
  dsimp only
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (out : Array Binary32) => out.size = k ∧ Or2ArrayAll Binary32.Finite out)
    w.iface.maxActions.word.toNat 0 (Array.mkEmpty w.iface.maxActions.word.toNat)
    (fun out a =>
      let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 state.head.wBias a))
      CostedWith.bind (Acorn.Cslu.dotWideCosted state.head.wLin obs state.cfg.baseCfg.obsDim (a * state.cfg.baseCfg.obsDim) q0)
        fun q1 =>
          CostedWith.bind (Acorn.Cslu.dotWideCosted state.head.wNl feats state.cfg.baseCfg.bankSize (a * state.cfg.baseCfg.bankSize) q1)
            fun q2 =>
              CostedWith.bind (Acorn.Cslu.dotWideCosted state.memHead.wMem hNext state.cfg.memUnits (a * state.cfg.memUnits) q2)
                fun q3 =>
                  CostedWith.op .readoutDot (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow q3))))
    ⟨rfl, or2ArrayAll_empty⟩
    fun k out ⟨hSz, hFin⟩ => by
      dsimp only
      simp only [csluCostedBind_val, CostedWith.op_val]
      exact ⟨by rw [Array.size_push, hSz],
        or2ArrayAll_push hFin (Acorn.Cslu.admitCsluOp_default_finite _)⟩
  simpa only [Nat.zero_add] using h

private theorem csluEncodeObs_wf (w : Acorn.Wire.WireInterface)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    let r := (encodeObsCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg obs).val
    r.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite r := by
  have hSz := encodeObs_size
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
    (Acorn.Cslu.Config.forWire w).baseCfg obs
  have hFin : ArrayAll Binary32.Finite
      (encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg obs).val := by
    unfold encodeObsCosted; simp only [csluCostedBind_val]
    exact Acorn.Cslu.foldNatCosted_preserves' (ArrayAll Binary32.Finite)
      (Acorn.Cslu.Config.forWire w).baseCfg.obsDim _ _
      (Acorn.Cslu.arrayAll_empty _) fun a _ hf => by
        simp only [CostedWith.op_val]
        exact Acorn.Cslu.arrayAll_push hf (Acorn.Cslu.admit32_finite _)
  exact ⟨hSz, hFin⟩

private theorem csluSelectActionRaw_rng_nonzero {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (rng : Acorn.Rng.Xoshiro256)
    (hr : rng ≠ .zero) : (selectActionRawCosted ops cfg qVals mask rng).val.2 ≠ .zero := by
  unfold selectActionRawCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have h1 : rng.nextF64.2 ≠ .zero := Acorn.Rng.advance_nonzero 1 rng hr
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (fb : Fin w.iface.maxActions.word.toNat),
      (pickFromArray items fb rng.nextF64.2).2 ≠ .zero := fun _ _ => by
    unfold pickFromArray; dsimp only; split <;> exact Acorn.Rng.advance_nonzero 1 _ h1
  split
  · exact hPick _ _
  · exact hPick _ _

private theorem csluUpdateBlockBetas_wf (w : Acorn.Wire.WireInterface)
    (block : Block) (range : Interval32)
    (hRange : ∀ b db, range.Contains (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg block b db))
    (count base n : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBSz : betas.size = n) (hBBd : ArrayAll range.Contains betas)
    (hVSz : vs.size = n) (hVNn : ArrayAll NonnegFinite vs) :
    let u := (updateBlockBetasCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg block count base td xs betas hs vs).val
    u.2.1.size = n ∧ ArrayAll range.Contains u.2.1 ∧
    u.2.2.2.size = n ∧ ArrayAll NonnegFinite u.2.2.2 := by
  unfold updateBlockBetasCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hP1 : let t := (Acorn.R2A2Cap.foldNatCosted count (betas, Binary32.zero, vs) fun (bArr, acc, vArr) i =>
      let idx := base + i
      let xi := getB32 xs i
      let (vNew, dB) := computeDb
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg td xi (getB32 hs idx) (getB32 vArr idx)
      let bNew := updateBetaOp
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg block (getB32 bArr idx) dB
      let term := admitOp
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        ((stepSizeOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta (setB32 bArr idx bNew,
        admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          (acc.add term), setB32 vArr idx vNew)).val
      t.1.size = n ∧ ArrayAll range.Contains t.1 ∧ t.2.2.size = n ∧ ArrayAll NonnegFinite t.2.2 := by
    refine Acorn.Cslu.r2a2FoldNatCosted_preserves'
      (fun acc : Array Binary32 × Binary32 × Array Binary32 =>
        acc.1.size = n ∧ ArrayAll range.Contains acc.1 ∧ acc.2.2.size = n ∧ ArrayAll NonnegFinite acc.2.2)
      count 0 _ _ ⟨hBSz, hBBd, hVSz, hVNn⟩ fun a k ⟨bs, bb, vsz, vnn⟩ => by
      dsimp only; simp only [CostedWith.op_val]
      rw [csluUpdateBetaOp_r2a2For]
      exact ⟨(setB32_size _ _ _).trans bs, Acorn.Cslu.arrayAll_setB32 bb _ (hRange _ _),
        (setB32_size _ _ _).trans vsz,
        Acorn.Cslu.arrayAll_setB32 vnn _
          (csluComputeDb_nonnegFinite w _ _ _ _ (Acorn.Cslu.getB32_nonnegFinite vnn _))⟩
  split
  · simp only [CostedWith.op_val]
    refine (fun (hP2 : _ ∧ _) => ⟨hP2.1, hP2.2, hP1.2.2.1, hP1.2.2.2⟩)
      (Acorn.Cslu.r2a2FoldNatCosted_preserves'
        (fun a : Array Binary32 => a.size = n ∧ ArrayAll range.Contains a)
        count 0 _ _ ⟨hP1.1, hP1.2.1⟩ fun a k ⟨bs, bb⟩ => by
          simp only [CostedWith.op_val]; split
          · rw [csluUpdateBetaOp_r2a2For]
            exact ⟨(setB32_size _ _ _).trans bs, Acorn.Cslu.arrayAll_setB32 bb _ (hRange _ _)⟩
          · exact ⟨bs, bb⟩)
  · simp only [CostedWith.op_val]; exact hP1

private theorem csluUpdateWeightSlice_wf (w : Acorn.Wire.WireInterface)
    (td effA : Binary32) (count base n : Nat) (xs ws alphas hs : Array Binary32)
    (hWSz : ws.size = n) (hWFin : ArrayAll Binary32.Finite ws)
    (hHSz : hs.size = n) (hHFin : ArrayAll Binary32.Finite hs) :
    let r := (updateWeightSliceCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
      td effA count base xs ws alphas hs).val
    r.1.size = n ∧ ArrayAll Binary32.Finite r.1 ∧ r.2.size = n ∧ ArrayAll Binary32.Finite r.2 := by
  unfold updateWeightSliceCosted
  exact Acorn.Cslu.r2a2FoldNatCosted_preserves'
    (fun acc : Array Binary32 × Array Binary32 =>
      acc.1.size = n ∧ ArrayAll Binary32.Finite acc.1 ∧ acc.2.size = n ∧ ArrayAll Binary32.Finite acc.2)
    count 0 (ws, hs) _ ⟨hWSz, hWFin, hHSz, hHFin⟩ fun p k ⟨wsz, wf, hsz, hf⟩ => by
    dsimp only; simp only [CostedWith.op_val]
    exact ⟨(setB32_size _ _ _).trans wsz, Acorn.Cslu.arrayAll_setB32 wf _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hsz, Acorn.Cslu.arrayAll_setB32 hf _ (csluSaturate_weight_finite w _)⟩

private theorem csluUpdateReadout_wf (w : Acorn.Wire.WireInterface)
    (hd : ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hHd : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hMh : Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let res := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) hd mh pr td).val
    Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat res.1 ∧
      Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat res.2 := by
  unfold Acorn.Cslu.updateReadoutCsluCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hLinB := csluUpdateBlockBetas_wf w .linear r2a2CapBetaLinRange
    (csluUpdateBeta32_lin_contains w) (Acorn.Cslu.Config.forWire w).baseCfg.obsDim
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) td pr.base.obs hd.betaLin hd.hLin hd.vLin
    hHd.betaLinSize hHd.betaLinBounded hHd.vLinSize hHd.vLinNonneg
  have hNlB := csluUpdateBlockBetas_wf w .nonlinear r2a2CapBetaNlRange
    (csluUpdateBeta32_nl_contains w) (Acorn.Cslu.Config.forWire w).baseCfg.bankSize
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) td pr.base.feats hd.betaNl hd.hNl hd.vNl
    hHd.betaNlSize hHd.betaNlBounded hHd.vNlSize hHd.vNlNonneg
  have hMemB := csluUpdateBlockBetas_wf w .linear r2a2CapBetaLinRange
    (csluUpdateBeta32_lin_contains w) (Acorn.Cslu.Config.forWire w).memUnits
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits) td pr.prevH mh.betaMem mh.hMem mh.vMem
    hMh.betaMemSize hMh.betaMemBounded hMh.vMemSize hMh.vMemNonneg
  have hLinW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) pr.base.obs hd.wLin alphas hd.hLin
    hHd.wLinSize hHd.wLinFinite hHd.hLinSize hHd.hLinFinite
  have hNlW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) pr.base.feats hd.wNl alphas hd.hNl
    hHd.wNlSize hHd.wNlFinite hHd.hNlSize hHd.hNlFinite
  have hMemW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).memUnits
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits) pr.prevH mh.wMem alphas mh.hMem
    hMh.wMemSize hMh.wMemFinite hMh.hMemSize hMh.hMemFinite
  have hVB := csluComputeDb_nonnegFinite w td Binary32.one (getB32 hd.hBias pr.base.action.val)
    (getB32 hd.vBias pr.base.action.val) (Acorn.Cslu.getB32_nonnegFinite hHd.vBiasNonneg _)
  exact ⟨⟨(hLinW _ _).1, (hLinW _ _).2.1, hLinB.1, hLinB.2.1, (hLinW _ _).2.2.1, (hLinW _ _).2.2.2,
      hLinB.2.2.1, hLinB.2.2.2,
      (hNlW _ _).1, (hNlW _ _).2.1, hNlB.1, hNlB.2.1, (hNlW _ _).2.2.1, (hNlW _ _).2.2.2,
      hNlB.2.2.1, hNlB.2.2.2,
      (setB32_size _ _ _).trans hHd.wBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.wBiasFinite _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.betaBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.betaBiasBounded _ (by split <;> exact csluUpdateBeta32_bias_contains w _ _),
      (setB32_size _ _ _).trans hHd.hBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.hBiasFinite _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.vBiasSize, Acorn.Cslu.arrayAll_setB32 hHd.vBiasNonneg _ hVB⟩,
    ⟨(hMemW _ _).1, (hMemW _ _).2.1, hMemB.1, hMemB.2.1, (hMemW _ _).2.2.1, (hMemW _ _).2.2.2,
      hMemB.2.2.1, hMemB.2.2.2⟩⟩

private theorem csluUpdateBankBackprop_wf (w : Acorn.Wire.WireInterface)
    (sp : SparseParams) (cr : Acorn.Cslu.CrossExtra) (oldWNl : Array Binary32)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr) :
    let res := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) sp cr oldWNl pr td).val
    Acorn.Cslu.WellFormedSparse res.1 ∧ Acorn.Cslu.WellFormedCross res.2 := by
  unfold Acorn.Cslu.updateBankBackpropCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun p : SparseParams × Acorn.Cslu.CrossExtra =>
      Acorn.Cslu.WellFormedSparse p.1 ∧ Acorn.Cslu.WellFormedCross p.2)
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize (sp, cr) _ ⟨hSp, hCr⟩ fun (curSp, curCr) u ⟨hS, hC⟩ => by
      simp only [CostedWith.ite_val]
      split
      · simp only [CostedWith.op_val]; exact ⟨hS, hC⟩
      · have hVSp : ∀ wOut pPre qPre spLr vSpOld isBilinear,
            NonnegFinite (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) td wOut pPre qPre spLr vSpOld isBilinear).2.2 := by
          intro _ _ _ _ _ _; unfold Acorn.Cslu.bankUnitSteps; exact Acorn.Cslu.admitNonneg32_nonnegFinite _
        split
        · unfold Acorn.Cslu.updatePool1BackpropCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          refine Acorn.Cslu.foldNatCosted_apply
            (P := fun a => a.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite a)
            (Q := fun gw =>
              Acorn.Cslu.WellFormedSparse
                { curSp with
                  valW := setB32 curSp.valW _ (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  gateB := setB32 curSp.gateB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              Acorn.Cslu.WellFormedCross { curCr with gateWMem := gw }) _ _ _
            ⟨hC.gateWMemSize, hC.gateWMemFinite⟩
            (fun a _ ⟨sz, fn⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans sz,
                Acorn.Cslu.arrayAll_setB32 fn _ (Acorn.Cslu.clampParam32_weight_finite w _)⟩)
            fun _ hGw =>
              ⟨⟨(setB32_size _ _ _).trans hS.valWSize,
                  Acorn.Cslu.arrayAll_setB32 hS.valWFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  hS.valBSize, hS.valBFinite, hS.gateWSize, hS.gateWFinite,
                  (setB32_size _ _ _).trans hS.gateBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.gateBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize,
                  Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩,
                ⟨hC.pool1ValIdxSize, hC.pool1ValIdxLt, hGw.1, hGw.2, hC.crossBoundSize, hC.bankResetCntSize⟩⟩
        · simp only [csluCostedBind_val, CostedWith.op_val]
          unfold Acorn.Cslu.updatePool0BackpropCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          refine Acorn.Cslu.foldNatCosted_apply
            (P := fun p : Array Binary32 × Array Binary32 =>
              p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1 ∧
              p.2.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.2)
            (Q := fun p =>
              Acorn.Cslu.WellFormedSparse
                { curSp with
                  valW := p.1
                  valB := setB32 curSp.valB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  gateW := p.2
                  gateB := setB32 curSp.gateB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              Acorn.Cslu.WellFormedCross curCr) _ _ _
            ⟨hS.valWSize, hS.valWFinite, hS.gateWSize, hS.gateWFinite⟩
            (fun p _ ⟨s1, f1, s2, f2⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans s1,
                Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.clampParam32_weight_finite w _),
                (setB32_size _ _ _).trans s2,
                Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.clampParam32_weight_finite w _)⟩)
            fun _ hW =>
              ⟨⟨hW.1, hW.2.1,
                  (setB32_size _ _ _).trans hS.valBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.valBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  hW.2.2.1, hW.2.2.2,
                  (setB32_size _ _ _).trans hS.gateBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.gateBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize,
                  Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩, hC⟩

private theorem csluL2ProjectMatrix_wf (rows cols n : Nat) (maxNorm : Binary32)
    (ws : Array Binary32) (hSz : ws.size = n) (hFin : ArrayAll Binary32.Finite ws) :
    let res := (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps rows cols maxNorm ws).val
    res.size = n ∧ ArrayAll Binary32.Finite res := by
  unfold Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.l2ProjectRowCosted
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun a => a.size = n ∧ ArrayAll Binary32.Finite a) rows ws _
    ⟨hSz, hFin⟩ fun a _ ⟨sz, fn⟩ => by
      simp only [csluCostedBind_val, CostedWith.ite_val]
      split
      · exact Acorn.Cslu.foldNatCosted_preserves'
          (fun x => x.size = n ∧ ArrayAll Binary32.Finite x) cols a _
          ⟨sz, fn⟩ fun x _ ⟨xs, xf⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans xs,
              Acorn.Cslu.arrayAll_setB32 xf _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩
      · simp only [CostedWith.op_val]; exact ⟨sz, fn⟩

private theorem csluApplyParamSlice_wf (cfg : Acorn.Cslu.Config) (k : Acorn.Cslu.ParamKind)
    (P : Binary32 → Prop) (hClamp : ∀ x, P (Acorn.Cslu.clampParam32 cfg k x))
    (sc : Binary32) (count n : Nat) (th rs : Array Binary32)
    (hSz : th.size = n) (hP : ArrayAll P th) :
    let res := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg k sc count th rs).val
    res.size = n ∧ ArrayAll P res := by
  unfold Acorn.Cslu.applyParamSliceCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves' (fun a => a.size = n ∧ ArrayAll P a) count th _ ⟨hSz, hP⟩
    fun a _ ⟨sz, hp⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨sz, hp⟩
      · exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 hp _ (hClamp _)⟩

private theorem csluRecLearnBiasVec_wf (cfg : Acorn.Cslu.Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = Acorn.Cslu.csluMemUnits) (hNn : ArrayAll NonnegFinite vs) :
    let r := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite r.1 := by
  unfold Acorn.Cslu.recLearnBiasVecCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 n _ ?_⟩
      unfold Acorn.Cslu.slotStepUpdate; dsimp only; split
      · exact Acorn.Cslu.getB32_nonnegFinite n _
      · exact Acorn.Cslu.admitNonneg32_nonnegFinite _

private theorem csluRecLearnMat_wf (cfg : Acorn.Cslu.Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = Acorn.Cslu.csluMemSlots) (hNn : ArrayAll NonnegFinite vs) :
    let r := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite r.1 := by
  unfold Acorn.Cslu.recLearnMatCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 n _ ?_⟩
      unfold Acorn.Cslu.slotStepUpdate; dsimp only; split
      · exact Acorn.Cslu.getB32_nonnegFinite n _
      · exact Acorn.Cslu.admitNonneg32_nonnegFinite _

private theorem csluRecLearn_wf_gen (cfg : Acorn.Cslu.Config)
    (hBgClamp : ∀ x, Acorn.Cslu.csluBgRange.Contains (Acorn.Cslu.clampParam32 cfg .gateBias x))
    (hBvClamp : ∀ x, Acorn.Cslu.csluBvRange.Contains (Acorn.Cslu.clampParam32 cfg .valBias x))
    (hWClamp : ∀ x, (Acorn.Cslu.clampParam32 cfg .weight x).Finite)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val := by
  unfold Acorn.Cslu.recLearnCosted; simp only [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact hR
  · simp only [csluCostedBind_val, CostedWith.ite_val]
    split
    · unfold Acorn.Cslu.recLearnCoreCosted; dsimp only
      rw [csluCostedBind_val]
      have hvBg := csluRecLearnBiasVec_wf cfg td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64
        hR.vBgSize hR.vBgNonneg
      generalize (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = rBg at hvBg ⊢
      rw [csluCostedBind_val]
      have hvBv := csluRecLearnBiasVec_wf cfg td jPrev rec.traces.eBv rec.traces.vBv rBg.2.2
        hR.vBvSize hR.vBvNonneg
      generalize (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBv rec.traces.vBv rBg.2.2).val = rBv at hvBv ⊢
      rw [csluCostedBind_val]
      have hvWg := csluRecLearnMat_wf cfg td jPrev rec.traces.eWg rec.traces.vWg rBv.2.2
        hR.vWgSize hR.vWgNonneg
      generalize (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWg rec.traces.vWg rBv.2.2).val = rWg at hvWg ⊢
      rw [csluCostedBind_val]
      have hvWv := csluRecLearnMat_wf cfg td jPrev rec.traces.eWv rec.traces.vWv rWg.2.2
        hR.vWvSize hR.vWvNonneg
      generalize (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWv rec.traces.vWv rWg.2.2).val = rWv at hvWv ⊢
      generalize Acorn.Cslu.defaultCsluOps.capScale (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (rWv.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))) cfg.etaRec = sc
      rw [csluCostedBind_val]
      have hBg := csluApplyParamSlice_wf cfg .gateBias Acorn.Cslu.csluBgRange.Contains
        hBgClamp sc cfg.memUnits Acorn.Cslu.csluMemUnits
        rec.params.bg rBg.2.1 hR.bgSize hR.bgBounded
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .gateBias sc
        cfg.memUnits rec.params.bg rBg.2.1).val = bg' at hBg ⊢
      rw [csluCostedBind_val]
      have hBv := csluApplyParamSlice_wf cfg .valBias Acorn.Cslu.csluBvRange.Contains
        hBvClamp sc cfg.memUnits Acorn.Cslu.csluMemUnits
        rec.params.bv rBv.2.1 hR.bvSize hR.bvBounded
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .valBias sc
        cfg.memUnits rec.params.bv rBv.2.1).val = bv' at hBv ⊢
      rw [csluCostedBind_val]
      have hWg1 := csluApplyParamSlice_wf cfg .weight Binary32.Finite
        hWClamp sc (cfg.memUnits * cfg.sparseFanIn)
        Acorn.Cslu.csluMemSlots rec.params.wg rWg.2.1 hR.wgSize hR.wgFinite
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .weight sc
        (cfg.memUnits * cfg.sparseFanIn) rec.params.wg rWg.2.1).val = wg1 at hWg1 ⊢
      rw [csluCostedBind_val]
      have hWv1 := csluApplyParamSlice_wf cfg .weight Binary32.Finite
        hWClamp sc (cfg.memUnits * cfg.sparseFanIn)
        Acorn.Cslu.csluMemSlots rec.params.wv rWv.2.1 hR.wvSize hR.wvFinite
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .weight sc
        (cfg.memUnits * cfg.sparseFanIn) rec.params.wv rWv.2.1).val = wv1 at hWv1 ⊢
      rw [csluCostedBind_val]
      have hWg2 := csluL2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn Acorn.Cslu.csluMemSlots
        cfg.gateL2Max wg1 hWg1.1 hWg1.2
      generalize (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps cfg.memUnits
        cfg.sparseFanIn cfg.gateL2Max wg1).val = wg2 at hWg2 ⊢
      rw [csluCostedBind_val, CostedWith.op_val]
      have hWv2 := csluL2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn Acorn.Cslu.csluMemSlots
        cfg.valL2Max wv1 hWv1.1 hWv1.2
      generalize (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps cfg.memUnits
        cfg.sparseFanIn cfg.valL2Max wv1).val = wv2 at hWv2 ⊢
      exact { hR with
        bgSize := hBg.1, bgBounded := hBg.2, bvSize := hBv.1, bvBounded := hBv.2,
        wgSize := hWg2.1, wgFinite := hWg2.2, wvSize := hWv2.1, wvFinite := hWv2.2,
        vBgSize := hvBg.1, vBgNonneg := hvBg.2, vBvSize := hvBv.1, vBvNonneg := hvBv.2,
        vWgSize := hvWg.1, vWgNonneg := hvWg.2, vWvSize := hvWv.1, vWvNonneg := hvWv.2 }
    · simp only [CostedWith.op_val]; exact hR

private theorem csluRecLearn_wf (w : Acorn.Wire.WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32) (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w) rec jPrev td).val :=
  csluRecLearn_wf_gen (Acorn.Cslu.Config.forWire w)
    (Acorn.Cslu.clampParam32_bg_contains w) (Acorn.Cslu.clampParam32_bv_contains w)
    (Acorn.Cslu.clampParam32_weight_finite w) rec jPrev td hR

private theorem csluProposerUpdateLearn_wf (w : Acorn.Wire.WireInterface)
    (prop : Acorn.Cslu.ProposerState) (pa : Nat) (td : Binary32) (prevObs : Array Binary32)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerUpdateLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        (Acorn.Cslu.Config.forWire w) prop pa td prevObs).val := by
  unfold Acorn.Cslu.proposerUpdateLearnCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hTd :
      let t := (Acorn.Cslu.proposerUpdateTdStats Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps (Acorn.Cslu.Config.forWire w).proposer prop.tdStats pa td).2.2
      NonnegFinite t.tdEma ∧ NonnegFinite t.tdExcS2 ∧ NonnegFinite t.s1Td ∧
      t.varSeen < Acorn.Cslu.csluVarSeenCap ∧
      t.tdMean.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.tdMean ∧
      t.actDecay.size = w.iface.maxActions.word.toNat ∧ ArrayAll NonnegFinite t.actDecay ∧
      t.actSeen.size = w.iface.maxActions.word.toNat ∧ ArrayAll (· < Acorn.Cslu.csluActSeenCap) t.actSeen := by
    unfold Acorn.Cslu.proposerUpdateTdStats; dsimp only
    exact ⟨Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _,
      Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _,
      Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _, by unfold Acorn.Cslu.csluVarSeenCap; omega,
      (setB32_size _ _ _).trans hP.tdMeanSize,
      Acorn.Cslu.arrayAll_setB32 hP.tdMeanFinite _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
      (setB32_size _ _ _).trans hP.actDecaySize,
      Acorn.Cslu.arrayAll_setB32 hP.actDecayNonneg _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
      (csluSetNat_size _ _ _).trans hP.actSeenSize,
      Acorn.Cslu.arrayAll_setNat hP.actSeenLt _ (by unfold Acorn.Cslu.csluActSeenCap; omega)⟩
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Acorn.Cslu.ProposerTraces × Acorn.Cslu.ProposerVar =>
      q.1.z0.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.z0 ∧
      q.1.z1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.z1 ∧
      q.1.x2Ema.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.x2Ema ∧
      q.1.trM0.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM0 ∧
      q.1.trV0.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.trV0 ∧
      q.1.trM1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM1 ∧
      q.1.trV1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.trV1 ∧
      q.2.varM.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.2.varM ∧
      q.2.varS2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varS2 ∧
      q.2.varE2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varE2 ∧
      q.2.varS1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varS1 ∧
      q.2.varW2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varW2)
    (Q := fun q : Acorn.Cslu.ProposerTraces × Acorn.Cslu.ProposerVar =>
      Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        { prop with
          traces := q.1
          varStats := q.2
          tdStats := (Acorn.Cslu.proposerUpdateTdStats Acorn.Cslu.defaultCsluOps
            Acorn.Cslu.defaultProposerOps (Acorn.Cslu.Config.forWire w).proposer prop.tdStats pa td).2.2 })
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim (prop.traces, prop.varStats) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg,
      hP.trM0Size, hP.trM0Finite, hP.trV0Size, hP.trV0Nonneg,
      hP.trM1Size, hP.trM1Finite, hP.trV1Size, hP.trV1Nonneg,
      hP.varMSize, hP.varMFinite, hP.varS2Size, hP.varS2Nonneg,
      hP.varE2Size, hP.varE2Nonneg, hP.varS1Size, hP.varS1Nonneg, hP.varW2Size, hP.varW2Nonneg⟩
    (fun q j h => by
      simp only [CostedWith.op_val]
      unfold Acorn.Cslu.proposerUpdateTraceCell Acorn.Cslu.proposerUpdateVarCell; dsimp only
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _)⟩)
    fun _ hTV => { hP with
      z0Size := hTV.1, z0Finite := hTV.2.1, z1Size := hTV.2.2.1, z1Finite := hTV.2.2.2.1,
      x2EmaSize := hTV.2.2.2.2.1, x2EmaNonneg := hTV.2.2.2.2.2.1,
      trM0Size := hTV.2.2.2.2.2.2.1, trM0Finite := hTV.2.2.2.2.2.2.2.1,
      trV0Size := hTV.2.2.2.2.2.2.2.2.1, trV0Nonneg := hTV.2.2.2.2.2.2.2.2.2.1,
      trM1Size := hTV.2.2.2.2.2.2.2.2.2.2.1, trM1Finite := hTV.2.2.2.2.2.2.2.2.2.2.2.1,
      trV1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.1, trV1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varMSize := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varMFinite := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varE2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varE2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varW2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varW2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      tdEmaNonneg := hTd.1, tdExcS2Nonneg := hTd.2.1, s1TdNonneg := hTd.2.2.1,
      varSeenLt := hTd.2.2.2.1,
      tdMeanSize := hTd.2.2.2.2.1, tdMeanFinite := hTd.2.2.2.2.2.1,
      actDecaySize := hTd.2.2.2.2.2.2.1, actDecayNonneg := hTd.2.2.2.2.2.2.2.1,
      actSeenSize := hTd.2.2.2.2.2.2.2.2.1, actSeenLt := hTd.2.2.2.2.2.2.2.2.2 }

private theorem csluRecAdvanceTraces_wf (w : Acorn.Wire.WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (hR : Acorn.Cslu.WellFormedRec rec)
    (hHSz : fwdHNext.size = Acorn.Cslu.csluMemUnits) (hHFin : ArrayAll Binary32.Finite fwdHNext) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        rec obs fwdG fwdV fwdHNext).val := by
  unfold Acorn.Cslu.recAdvanceTracesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.2)
    (Q := fun q =>
      Acorn.Cslu.WellFormedRec
        { rec with
          traces := { rec.traces with eBg := q.1, eBv := q.2.1, eWg := q.2.2.1, eWv := q.2.2.2 }
          dyn := { rec.dyn with hCur := fwdHNext, hPrev := rec.dyn.hCur } })
    (Acorn.Cslu.Config.forWire w).memUnits
    (rec.traces.eBg, rec.traces.eBv, rec.traces.eWg, rec.traces.eWv) _
    ⟨hR.eBgSize, hR.eBgFinite, hR.eBvSize, hR.eBvFinite, hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite⟩
    (fun q i h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      refine Acorn.Cslu.foldNatCosted_apply
        (P := fun p : Array Binary32 × Array Binary32 =>
          p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Q := fun p =>
          (setB32 q.1 i _).size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.1 i _) ∧
          (setB32 q.2.1 i _).size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.2.1 i _) ∧
          p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Acorn.Cslu.Config.forWire w).sparseFanIn (q.2.2.1, q.2.2.2) _
        ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        (fun p _ ⟨s1, f1, s2, f2⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s1,
            Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans s2,
            Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩)
        fun _ hU =>
          ⟨(setB32_size _ _ _).trans h.1,
            Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans h.2.2.1,
            Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            hU.1, hU.2.1, hU.2.2.1, hU.2.2.2⟩)
    fun _ hTr => { hR with
      eBgSize := hTr.1, eBgFinite := hTr.2.1, eBvSize := hTr.2.2.1, eBvFinite := hTr.2.2.2.1,
      eWgSize := hTr.2.2.2.2.1, eWgFinite := hTr.2.2.2.2.2.1,
      eWvSize := hTr.2.2.2.2.2.2.1, eWvFinite := hTr.2.2.2.2.2.2.2,
      hCurSize := hHSz, hCurFinite := hHFin,
      hPrevSize := hR.hCurSize, hPrevFinite := hR.hCurFinite }

private theorem csluProposerAdvanceTraces_wf (w : Acorn.Wire.WireInterface)
    (prop : Acorn.Cslu.ProposerState) (obs : Array Binary32) (gBcast : Binary32)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        prop obs gBcast).val := by
  unfold Acorn.Cslu.proposerAdvanceTracesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.2)
    (Q := fun q =>
      Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        { prop with traces := { prop.traces with z0 := q.1, z1 := q.2.1, x2Ema := q.2.2 } })
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim (prop.traces.z0, prop.traces.z1, prop.traces.x2Ema) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg⟩
    (fun q _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1,
        Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _)⟩)
    fun _ hT => { hP with
      z0Size := hT.1, z0Finite := hT.2.1, z1Size := hT.2.2.1, z1Finite := hT.2.2.2.1,
      x2EmaSize := hT.2.2.2.2.1, x2EmaNonneg := hT.2.2.2.2.2 }

private theorem csluUpdateBankUtilities_wf (w : Acorn.Wire.WireInterface)
    (wNl feats hCur : Array Binary32) (st : UnitStats) (hSt : Acorn.Cslu.WellFormedStats st) :
    Acorn.Cslu.WellFormedStats
      (Acorn.Cslu.updateBankUtilitiesCsluCosted (Acorn.Cslu.Config.forWire w)
        w.iface.maxActions.word.toNat wNl feats hCur st).val := by
  unfold Acorn.Cslu.updateBankUtilitiesCsluCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      q.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = r2a2CapBankSize)
    (Q := fun q => Acorn.Cslu.WellFormedStats
      { fMean := q.1, fVar := q.2.1, rankUtil := q.2.2.1, unitAge := q.2.2.2 })
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge) _
    ⟨hSt.fMeanSize, hSt.fMeanFinite, hSt.fVarSize, hSt.fVarFinite,
      hSt.rankUtilSize, hSt.rankUtilFinite, hSt.unitAgeSize⟩
    (fun q _ h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admit32_finite _),
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_finite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_finite _),
        (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
    fun _ hU => ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩

private theorem csluResetPool1Unit_wf (w : Acorn.Wire.WireInterface) (u : Nat)
    (urRng : Acorn.Rng.Xoshiro256) (hd : ReadoutParams) (sp : SparseParams)
    (cr : Acorn.Cslu.CrossExtra) (prop : Acorn.Cslu.ProposerState)
    (hHd : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr)
    (hPr : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    let t := (Acorn.Cslu.resetPool1UnitCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
      w.iface.maxActions.word.toNat u urRng hd sp cr prop).val
    Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat t.1 ∧
    Acorn.Cslu.WellFormedSparse t.2.1 ∧ Acorn.Cslu.WellFormedCross t.2.2 := by
  unfold Acorn.Cslu.resetPool1UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hW1 : let p := (foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val
      p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1 :=
    Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
        p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hHd.wNlSize, hHd.wNlFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ (csluUnifWeight_default_finite _ _)⟩
  have hW2 : ∀ (wArr : Array Binary32) (m64 : Binary64),
      wArr.size = w.iface.maxActions.word.toNat * r2a2CapBankSize → ArrayAll Binary32.Finite wArr →
      let r := (foldNatCosted w.iface.maxActions.word.toNat wArr fun arr a =>
        let idx := a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u
        let v := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub m64))
        CostedWith.op .gtReplace (setB32 arr idx v)).val
      r.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite r := by
    intro wArr m64 sz fn
    refine Acorn.Cslu.foldNatCosted_preserves'
      (fun a => a.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite a)
      _ _ _ ⟨sz, fn⟩ fun a _ ⟨s, f⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s,
          Acorn.Cslu.arrayAll_setB32 f _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩
  have hW := hW2 _
    ((foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val.2.1.div
      (Binary64.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64)) hW1.1 hW1.2
  have hGw : ∀ rng1,
      let t := (foldNatCosted (Acorn.Cslu.Config.forWire w).memUnits (cr.gateWMem, rng1) fun (gw, r) i =>
        let idx := (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) * (Acorn.Cslu.Config.forWire w).memUnits + i
        if i % 2 == 1 then
          let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultGwScale r
          CostedWith.op .gtReplace (setB32 gw idx v, r1)
        else CostedWith.op .gtReplace (setB32 gw idx .zero, r)).val
      t.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite t.1 := by
    intro rng1
    refine Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Acorn.Rng.Xoshiro256 =>
        p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hCr.gateWMemSize, hCr.gateWMemFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; split
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ (csluUnifWeight_default_finite _ _)⟩
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ Acorn.Cslu.zero_finite⟩
  have hP1 : (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans
          ((u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx).size = Acorn.Cslu.csluHalfBank ∧
    ArrayAll (· < Acorn.Cslu.csluVarChanCap) (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans
          ((u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx) := by
    split
    · exact ⟨(csluSetNat_size _ _ _).trans hCr.pool1ValIdxSize,
        Acorn.Cslu.arrayAll_setNat hCr.pool1ValIdxLt _ (Acorn.Cslu.getNat_lt (by decide) hPr.topVarChansLt _)⟩
    · exact ⟨hCr.pool1ValIdxSize, hCr.pool1ValIdxLt⟩
  exact ⟨{ hHd with wNlSize := hW.1, wNlFinite := hW.2 },
    { hSp with
      valWSize := (setB32_size _ _ _).trans hSp.valWSize,
      valWFinite := Acorn.Cslu.arrayAll_setB32 hSp.valWFinite _ Acorn.Cslu.one_finite },
    ⟨hP1.1, hP1.2, (hGw _).1, (hGw _).2, (csluSetBool_size _ _ _).trans hCr.crossBoundSize, hCr.bankResetCntSize⟩⟩

private theorem csluRunBankGtPool_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    let r := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps state uStart count accrual isCross).val
    Acorn.Cslu.WellFormedState w r.1 ∧ r.2.1.Finite := by
  unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
  have hAccFin : (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((Acorn.Cslu.admitNonneg32 accrual).add
        (Acorn.Cslu.admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else Acorn.Cslu.admitNonneg32 accrual).Finite := by
    split
    · let iv : Interval32 := ⟨.zero, Binary32.one, by decide, by decide, by decide⟩
      exact (Interval32.saturate_contains iv _).1
    · exact Acorn.Cslu.admitNonneg32_finite _
  generalize (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((Acorn.Cslu.admitNonneg32 accrual).add
        (Acorn.Cslu.admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else Acorn.Cslu.admitNonneg32 accrual) = acc1 at hAccFin ⊢
  rw [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
  · simp only [csluCostedBind_val]
    cases (Acorn.Cslu.findBankPoolVictimCosted Acorn.Cslu.defaultCsluOps state.cfg
        w.iface.maxActions.word.toNat uStart count state.head.betaNl state.stats).val with
    | none => simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
    | some u =>
      simp only [csluCostedBind_val, CostedWith.ite_val, CostedWith.op_val]
      have hCfg := hWf.cfgEq
      have hHead1 : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat
          (replaceGtHeadCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cfg) state.cfg.baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val := by
        rw [hCfg]
        unfold replaceGtHeadCosted; simp only [csluCostedBind_val, CostedWith.op_val]
        refine Acorn.Cslu.r2a2FoldNatCosted_preserves'
          (Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat)
          w.iface.maxActions.word.toNat 0 state.head _ hWf.headWf fun cur a hCur => by
            simp only [CostedWith.op_val]
            exact { hCur with
              wBiasSize := (setB32_size _ _ _).trans hCur.wBiasSize,
              wBiasFinite := Acorn.Cslu.arrayAll_setB32 hCur.wBiasFinite _ (csluBiasTransfer32_finite w _ _ _),
              wNlSize := (setB32_size _ _ _).trans hCur.wNlSize,
              wNlFinite := Acorn.Cslu.arrayAll_setB32 hCur.wNlFinite _ Acorn.Cslu.zero_finite,
              betaNlSize := (setB32_size _ _ _).trans hCur.betaNlSize,
              betaNlBounded := Acorn.Cslu.arrayAll_setB32 hCur.betaNlBounded _ (csluUpdateBeta32_nl_contains w _ _),
              hNlSize := (setB32_size _ _ _).trans hCur.hNlSize,
              hNlFinite := Acorn.Cslu.arrayAll_setB32 hCur.hNlFinite _ Acorn.Cslu.zero_finite,
              vNlSize := (setB32_size _ _ _).trans hCur.vNlSize,
              vNlNonneg := Acorn.Cslu.arrayAll_setB32 hCur.vNlNonneg _ Acorn.Cslu.zero_nonnegFinite }
      have hSt' : Acorn.Cslu.WellFormedStats (resetGtStats u state.stats) := by
        unfold resetGtStats
        exact ⟨(setB32_size _ _ _).trans hWf.statsWf.fMeanSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.fMeanFinite _ Acorn.Cslu.zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.fVarSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.fVarFinite _ Acorn.Cslu.zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.rankUtilSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.rankUtilFinite _ Acorn.Cslu.zero_finite,
          (csluSetNat_size _ _ _).trans hWf.statsWf.unitAgeSize⟩
      have hReplaceSp : ∀ (rng0 : Acorn.Rng.Xoshiro256),
          Acorn.Cslu.WellFormedSparse (replaceGtSparseCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cfg)
            state.cfg.baseCfg u state.sparse rng0).val.1 := by
        intro rng0
        unfold replaceGtSparseCosted; simp only [csluCostedBind_val, CostedWith.op_val]
        refine Acorn.Cslu.r2a2FoldNatCosted_apply
          (P := fun q : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
            q.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.1 ∧
            q.2.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.2.1)
          (Q := fun q =>
            Acorn.Cslu.WellFormedSparse
              { state.sparse with
                valW := q.1
                valB := setB32 state.sparse.valB u .zero
                gateW := q.2.1
                gateB := setB32 state.sparse.gateB u .zero
                vSp := setB32 state.sparse.vSp u .zero })
          (state.cfg.baseCfg.fanIn / 2) _ _
          ⟨hWf.sparseWf.valWSize, hWf.sparseWf.valWFinite, hWf.sparseWf.gateWSize, hWf.sparseWf.gateWFinite⟩
          (fun q _ ⟨s1, f1, s2, f2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans s1, Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.admit32_finite _),
              (setB32_size _ _ _).trans s2, Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.admit32_finite _)⟩)
          fun _ hSp =>
            ⟨hSp.1, hSp.2.1, (setB32_size _ _ _).trans hWf.sparseWf.valBSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.valBFinite _ Acorn.Cslu.zero_finite,
              hSp.2.2.1, hSp.2.2.2, (setB32_size _ _ _).trans hWf.sparseWf.gateBSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.gateBFinite _ Acorn.Cslu.zero_finite,
              (setB32_size _ _ _).trans hWf.sparseWf.vSpSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite⟩
      cases isCross with
      | true =>
        simp only [↓reduceIte]
        have hP1 := csluResetPool1Unit_wf w u
          (Acorn.Rng.Xoshiro256.seed
            (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
              (Acorn.Cslu.getU32 state.cross.bankResetCnt u + 1).toUInt64))
          (replaceGtHeadCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
            (Acorn.Cslu.Config.forWire w).baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val
          state.sparse state.cross state.prop (hCfg ▸ hHead1) hWf.sparseWf hWf.crossWf hWf.propWf
        rw [hCfg]
        exact ⟨{ hWf with
          cfgEq := rfl
          sparseWf := { hP1.2.1 with
            valBSize := (setB32_size _ _ _).trans hP1.2.1.valBSize,
            valBFinite := Acorn.Cslu.arrayAll_setB32 hP1.2.1.valBFinite _ Acorn.Cslu.zero_finite,
            gateBSize := (setB32_size _ _ _).trans hP1.2.1.gateBSize,
            gateBFinite := Acorn.Cslu.arrayAll_setB32 hP1.2.1.gateBFinite _ Acorn.Cslu.zero_finite,
            vSpSize := (setB32_size _ _ _).trans hP1.2.1.vSpSize,
            vSpNonneg := Acorn.Cslu.arrayAll_setB32 hP1.2.1.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }
          crossWf := { hP1.2.2 with bankResetCntSize := (csluSetU32_size _ _ _).trans hP1.2.2.bankResetCntSize }
          headWf := hP1.1
          statsWf := hSt' }, Acorn.Cslu.admitNonneg32_finite _⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ hWf with
          sparseWf := { hReplaceSp _ with
            valBSize := (setB32_size _ _ _).trans (hReplaceSp _).valBSize,
            valBFinite := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).valBFinite _ Acorn.Cslu.zero_finite,
            gateBSize := (setB32_size _ _ _).trans (hReplaceSp _).gateBSize,
            gateBFinite := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).gateBFinite _ Acorn.Cslu.zero_finite,
            vSpSize := (setB32_size _ _ _).trans (hReplaceSp _).vSpSize,
            vSpNonneg := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }
          crossWf := { hWf.crossWf with bankResetCntSize := (csluSetU32_size _ _ _).trans hWf.crossWf.bankResetCntSize }
          headWf := hHead1
          statsWf := hSt' }, Acorn.Cslu.admitNonneg32_finite _⟩

private theorem csluInsertTopK_preserves {k : Nat} (hk : 0 < k) (topN obsDim : Nat) (isVar : Bool)
    (sz : Nat) (idxs : Array Nat) (vals : Array Binary32) (ch : Nat) (sc : Binary32)
    (hSz : idxs.size = sz) (hLt : ArrayAll (· < k) idxs) (hCh : ch < k) :
    let r := (Acorn.Cslu.insertTopKCosted topN obsDim isVar idxs vals ch sc).val
    r.1.size = sz ∧ ArrayAll (· < k) r.1 := by
  unfold Acorn.Cslu.insertTopKCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun t : Array Nat × Array Binary32 × Nat × Binary32 =>
      t.1.size = sz ∧ ArrayAll (· < k) t.1 ∧ t.2.2.1 < k)
    (Q := fun t => t.1.size = sz ∧ ArrayAll (· < k) t.1)
    topN (idxs, vals, ch, sc) _ ⟨hSz, hLt, hCh⟩
    (fun t _ ⟨s, al, cl⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨(csluSetNat_size _ _ _).trans s, Acorn.Cslu.arrayAll_setNat al _ cl,
          Acorn.Cslu.getNat_lt hk al _⟩
      · exact ⟨s, al, cl⟩)
    fun _ h => ⟨h.1, h.2.1⟩

private theorem csluComputeChanVarScores_nonneg (pOps : Acorn.Cslu.ProposerOps) (cfg : Acorn.Cslu.Config)
    (td : Acorn.Cslu.ProposerTd) (vs : Acorn.Cslu.ProposerVar) (j : Nat) :
    NonnegFinite (Acorn.Cslu.computeChanVarScores pOps cfg td vs j).2 := by
  unfold Acorn.Cslu.computeChanVarScores
  by_cases h1 : td.varSeen < 64
  · rw [ite_eq_left h1]; exact Acorn.Cslu.zero_nonnegFinite
  · rw [ite_eq_right h1]; dsimp only
    split
    · exact Acorn.Cslu.admitNonneg32_nonnegFinite _
    · exact Acorn.Cslu.zero_nonnegFinite

private theorem csluProposerRefreshScores_wf_gen (cfg : Acorn.Cslu.Config)
    (hObsEq : cfg.baseCfg.obsDim = Acorn.Cslu.csluObsDim) (actCount : Nat)
    (wLin : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hP : Acorn.Cslu.WellFormedProposer actCount prop) :
    Acorn.Cslu.WellFormedProposer actCount
      (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps
        cfg actCount wLin prop).val := by
  unfold Acorn.Cslu.proposerRefreshScoresCosted; dsimp only
  simp only [csluCostedBind_val, CostedWith.op_val]
  have hRep : ∀ {α : Type} (n : Nat) (v : α),
      (replicateArrayCosted n v : CostedWith Acorn.Cslu.CsluSite (Array α)).val =
        Array.replicate n v := by
    intro α n v; unfold replicateArrayCosted
    simp only [csluCostedBind_val, CostedWith.pure_val, CostedWith.replicate_val]
    rfl
  have hTopEq : min cfg.baseCfg.obsDim Acorn.Cslu.csluTopChansK = Acorn.Cslu.csluTopChans := by
    rw [hObsEq]; rfl
  have hVarEq : min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK = Acorn.Cslu.csluTopVar := by
    rw [hObsEq]; rfl
  have hCnt : ∀ (vc : Array Nat),
      (foldNatCosted (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) 0 fun cnt k =>
        CostedWith.op (σ := Acorn.Cslu.CsluSite) .read (if getNat vc k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val ≤
        Acorn.Cslu.csluTopVar := by
    intro vc; rw [hVarEq]; unfold foldNatCosted
    refine Acorn.Cslu.foldNatRecCosted_bounded (fun k cnt => cnt ≤ k) Acorn.Cslu.csluTopVar
      Acorn.Cslu.csluTopVar 0 0 _ (by omega) (by omega) fun k cnt _ hc => by
        simp only [CostedWith.op_val]; split <;> omega
  refine Acorn.Cslu.foldNatCosted_bounded_apply
    (P := fun _ (q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat × Array Binary32 × Array Nat × Array Binary32) =>
      q.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.1 ∧
      q.2.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.2.1 ∧
      q.2.2.2.1.size = Acorn.Cslu.csluTopChans ∧ ArrayAll (· < Acorn.Cslu.csluObsIdxCap) q.2.2.2.1 ∧
      q.2.2.2.2.2.1.size = Acorn.Cslu.csluTopVar ∧ ArrayAll (· < Acorn.Cslu.csluVarChanCap) q.2.2.2.2.2.1)
    (Q := fun q =>
      Acorn.Cslu.WellFormedProposer actCount
        { prop with
          scores :=
            { chanScore := q.1, chanPeak := q.2.1, varScore := q.2.2.1,
              topChans := q.2.2.2.1, topVarChans := q.2.2.2.2.2.1,
              topVarCount := (foldNatCosted
                (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) 0
                fun cnt k => CostedWith.op (σ := Acorn.Cslu.CsluSite) .read
                  (if getNat q.2.2.2.2.2.1 k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val } })
    cfg.baseCfg.obsDim _ _
    ⟨hP.chanScoreSize, hP.chanScoreNonneg, hP.chanPeakSize, hP.chanPeakNonneg,
      hP.varScoreSize, hP.varScoreNonneg,
      by dsimp only; rw [hRep, hTopEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact Acorn.Cslu.arrayAll_replicate _ (by change 0 < 64; omega),
      by dsimp only; rw [hRep, hVarEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact Acorn.Cslu.arrayAll_replicate _ (by rw [hObsEq]; decide)⟩
    (fun j q hj h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      have hJ64 : j < Acorn.Cslu.csluObsIdxCap := by rw [hObsEq] at hj; exact hj
      have hJ65 : j < Acorn.Cslu.csluVarChanCap := by
        rw [hObsEq] at hj; unfold Acorn.Cslu.csluObsDim Acorn.Cslu.csluVarChanCap at *; omega
      have hIns1 := fun sc => csluInsertTopK_preserves (k := Acorn.Cslu.csluObsIdxCap) (by decide)
        (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopChansK) cfg.baseCfg.obsDim false Acorn.Cslu.csluTopChans
        q.2.2.2.1 q.2.2.2.2.1 j sc h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hJ64
      have hIns2 := fun sc => csluInsertTopK_preserves (k := Acorn.Cslu.csluVarChanCap) (by decide)
        (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) cfg.baseCfg.obsDim true Acorn.Cslu.csluTopVar
        q.2.2.2.2.2.1 q.2.2.2.2.2.2 j sc h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 hJ65
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (csluComputeChanVarScores_nonneg _ _ _ _ j),
        (hIns1 _).1, (hIns1 _).2, (hIns2 _).1, (hIns2 _).2⟩)
    fun q hM => { hP with
      chanScoreSize := hM.1, chanScoreNonneg := hM.2.1,
      chanPeakSize := hM.2.2.1, chanPeakNonneg := hM.2.2.2.1,
      varScoreSize := hM.2.2.2.2.1, varScoreNonneg := hM.2.2.2.2.2.1,
      topChansSize := hM.2.2.2.2.2.2.1, topChansLt := hM.2.2.2.2.2.2.2.1,
      topVarChansSize := hM.2.2.2.2.2.2.2.2.1, topVarChansLt := hM.2.2.2.2.2.2.2.2.2,
      topVarCountLt := by
        have hc := hCnt q.2.2.2.2.2.1
        dsimp only; unfold Acorn.Cslu.csluTopVar at hc; unfold Acorn.Cslu.csluTopVarCountCap; omega }

private theorem csluProposerRefreshScores_wf (w : Acorn.Wire.WireInterface)
    (wLin : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps
        (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat wLin prop).val :=
  csluProposerRefreshScores_wf_gen (Acorn.Cslu.Config.forWire w) rfl
    w.iface.maxActions.word.toNat wLin prop hP

private theorem csluProposerTopMissing_lt (prop : Acorn.Cslu.ProposerState) (existing : Array Nat)
    (base count : Nat) (minScore : Binary32)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    match (Acorn.Cslu.proposerTopMissingCosted prop existing base count minScore).val with
    | none => True
    | some c => c < Acorn.Cslu.csluObsIdxCap := by
  unfold Acorn.Cslu.proposerTopMissingCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun o : Option Nat => match o with | none => True | some c => c < Acorn.Cslu.csluObsIdxCap)
    (min 16 prop.scores.topChans.size) none _ trivial fun picked? k h => by
      cases picked? with
      | some c => simp only [CostedWith.op_val]; exact h
      | none =>
        simp only [CostedWith.ite_val]
        by_cases hLt : (getB32 prop.scores.chanScore (getNat prop.scores.topChans k)).less minScore = true
        · rw [ite_eq_left hLt]; simp only [CostedWith.op_val]
        · rw [ite_eq_right hLt]; simp only [csluCostedBind_val, CostedWith.op_val]
          by_cases hDup : (Acorn.Cslu.containsInSliceCosted existing base count (getNat prop.scores.topChans k)).val = true
          · rw [ite_eq_left hDup]; trivial
          · rw [ite_eq_right hDup]; exact Acorn.Cslu.getNat_lt (by decide) hTc k

private theorem csluRecSlotRewireBatch_wf (cfg : Acorn.Cslu.Config) (stepCount : Nat)
    (rec : Acorn.Cslu.RecState) (prop : Acorn.Cslu.ProposerState)
    (hR : Acorn.Cslu.WellFormedRec rec)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recSlotRewireBatchCosted Acorn.Cslu.defaultProposerOps cfg stepCount rec prop).val := by
  unfold Acorn.Cslu.recSlotRewireBatchCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves' Acorn.Cslu.WellFormedRec (min 4 cfg.memUnits) rec _ hR fun cur bi hC => by
    simp only [csluCostedBind_val]
    let h := max 1 cfg.memUnits
    let u := (((stepCount / 128) * 4) % h + bi) % h
    have hCand := csluProposerTopMissing_lt prop cur.wiring.inIdx (u * cfg.sparseFanIn)
      cfg.sparseFanIn cfg.proposer.minProposalScore hTc
    cases hM : (Acorn.Cslu.proposerTopMissingCosted prop cur.wiring.inIdx (u * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.minProposalScore).val with
    | none => simp only [CostedWith.op_val]; exact hC
    | some newCh =>
      rw [hM] at hCand; simp only [csluCostedBind_val]
      cases (Acorn.Cslu.findRewireSlotCosted _ _ _ _ _ _).val with
      | none => simp only [CostedWith.op_val]; exact hC
      | some k =>
        simp only [CostedWith.op_val]; unfold Acorn.Cslu.rewireOneSlot
        exact { hC with
          wgSize := (setB32_size _ _ _).trans hC.wgSize,
          wgFinite := Acorn.Cslu.arrayAll_setB32 hC.wgFinite _ Acorn.Cslu.zero_finite,
          wvSize := (setB32_size _ _ _).trans hC.wvSize,
          wvFinite := Acorn.Cslu.arrayAll_setB32 hC.wvFinite _ Acorn.Cslu.zero_finite,
          eWgSize := (setB32_size _ _ _).trans hC.eWgSize,
          eWgFinite := Acorn.Cslu.arrayAll_setB32 hC.eWgFinite _ Acorn.Cslu.zero_finite,
          eWvSize := (setB32_size _ _ _).trans hC.eWvSize,
          eWvFinite := Acorn.Cslu.arrayAll_setB32 hC.eWvFinite _ Acorn.Cslu.zero_finite,
          vWgSize := (setB32_size _ _ _).trans hC.vWgSize,
          vWgNonneg := Acorn.Cslu.arrayAll_setB32 hC.vWgNonneg _ Acorn.Cslu.zero_nonnegFinite,
          vWvSize := (setB32_size _ _ _).trans hC.vWvSize,
          vWvNonneg := Acorn.Cslu.arrayAll_setB32 hC.vWvNonneg _ Acorn.Cslu.zero_nonnegFinite,
          inIdxSize := (csluSetNat_size _ _ _).trans hC.inIdxSize,
          inIdxLt := Acorn.Cslu.arrayAll_setNat hC.inIdxLt _ hCand,
          slotUtilSize := (setB32_size _ _ _).trans hC.slotUtilSize,
          slotUtilNonneg := Acorn.Cslu.arrayAll_setB32 hC.slotUtilNonneg _ Acorn.Cslu.zero_nonnegFinite,
          slotAgeSize := (csluSetNat_size _ _ _).trans hC.slotAgeSize }

private theorem csluCrossBindPool1_wf (cfg : Acorn.Cslu.Config) (sp : SparseParams)
    (cr : Acorn.Cslu.CrossExtra) (rankUtil : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr)
    (hTv : ArrayAll (· < Acorn.Cslu.csluVarChanCap) prop.scores.topVarChans) :
    let t := (Acorn.Cslu.crossBindPool1Costed cfg sp cr rankUtil prop).val
    Acorn.Cslu.WellFormedSparse t.1 ∧ Acorn.Cslu.WellFormedCross t.2 := by
  unfold Acorn.Cslu.crossBindPool1Costed; simp only [CostedWith.ite_val]
  split
  · refine Acorn.Cslu.foldNatCosted_preserves'
      (fun p => Acorn.Cslu.WellFormedSparse p.1 ∧ Acorn.Cslu.WellFormedCross p.2)
      (cfg.baseCfg.bankSize / 2) (sp, cr) _ ⟨hSp, hCr⟩ fun (cSp, cCr) pu ⟨hS, hC⟩ => by
        simp only [CostedWith.op_val]; split
        · split
          · have hC' : Acorn.Cslu.WellFormedCross
                { cCr with
                  pool1ValIdx := setNat cCr.pool1ValIdx pu
                    (getNat prop.scores.topVarChans (pu % min 8 prop.scores.topVarCount))
                  crossBound := Acorn.Cslu.setBool cCr.crossBound pu true } :=
              { hC with
                pool1ValIdxSize := (csluSetNat_size _ _ _).trans hC.pool1ValIdxSize,
                pool1ValIdxLt := Acorn.Cslu.arrayAll_setNat hC.pool1ValIdxLt _ (Acorn.Cslu.getNat_lt (by decide) hTv _),
                crossBoundSize := (csluSetBool_size _ _ _).trans hC.crossBoundSize }
            split
            · exact ⟨{ hS with
                valWSize := (setB32_size _ _ _).trans hS.valWSize,
                valWFinite := Acorn.Cslu.arrayAll_setB32 hS.valWFinite _ Acorn.Cslu.one_finite,
                valBSize := (setB32_size _ _ _).trans hS.valBSize,
                valBFinite := Acorn.Cslu.arrayAll_setB32 hS.valBFinite _ Acorn.Cslu.zero_finite,
                vSpSize := (setB32_size _ _ _).trans hS.vSpSize,
                vSpNonneg := Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }, hC'⟩
            · exact ⟨hS, hC'⟩
          · exact ⟨hS, hC⟩
        · exact ⟨hS, hC⟩
  · simp only [CostedWith.op_val]; exact ⟨hSp, hCr⟩

private theorem csluRecSlotAndCrossGt_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps state).val := by
  have hCfg := hWf.cfgEq
  unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hWr1 : Acorn.Cslu.WellFormedRec { state.mem with
      wiring := (Acorn.Cslu.updateSlotUtilitiesCosted state.cfg state.mem state.prop.traces.x2Ema).val } := by
    unfold Acorn.Cslu.updateSlotUtilitiesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun p : Array Binary32 × Array Nat =>
        p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite p.1 ∧ p.2.size = Acorn.Cslu.csluMemSlots)
      (Q := fun p =>
        Acorn.Cslu.WellFormedRec
          { state.mem with wiring := { state.mem.wiring with slotUtil := p.1, slotAge := p.2 } })
      (state.cfg.memUnits * state.cfg.sparseFanIn)
      (state.mem.wiring.slotUtil, state.mem.wiring.slotAge) _
      ⟨hWf.recWf.slotUtilSize, hWf.recWf.slotUtilNonneg, hWf.recWf.slotAgeSize⟩
      (fun p _ ⟨s1, n1, s2⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s1,
          Acorn.Cslu.arrayAll_setB32 n1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (csluSetNat_size _ _ _).trans s2⟩)
      fun _ hU => { hWf.recWf with slotUtilSize := hU.1, slotUtilNonneg := hU.2.1, slotAgeSize := hU.2.2 }
  split
  · simp only [CostedWith.op_val]
    have hProp1 : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps state.cfg
          w.iface.maxActions.word.toNat state.head.wLin state.prop).val := by
      rw [hCfg]; exact csluProposerRefreshScores_wf w state.head.wLin state.prop hWf.propWf
    exact { hWf with
      sparseWf := by
        dsimp only; split
        · exact (csluCrossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).1
        · exact hWf.sparseWf
      crossWf := by
        dsimp only; split
        · exact (csluCrossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).2
        · exact hWf.crossWf
      recWf := by
        dsimp only; split
        · exact csluRecSlotRewireBatch_wf state.cfg state.stepCount _ _ hWr1 hProp1.topChansLt
        · exact hWr1
      propWf := hProp1 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hWr1 }

private theorem csluResetRecUnitReadout_wf (w : Acorn.Wire.WireInterface) (v : Nat)
    (hMeanV : Binary32) (urRng : Acorn.Rng.Xoshiro256)
    (wb : Array Binary32) (mh : Acorn.Cslu.MemReadout)
    (hWbSz : wb.size = w.iface.maxActions.word.toNat) (hWbFin : ArrayAll Binary32.Finite wb)
    (hMh : Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let t := (Acorn.Cslu.resetRecUnitReadoutCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat v hMeanV urRng wb mh).val
    t.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.1 ∧
    Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat t.2 := by
  unfold Acorn.Cslu.resetRecUnitReadoutCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  let p1 := (foldNatCosted w.iface.maxActions.word.toNat (wb, mh) fun (wb0, mh0) a =>
      let idx := a * (Acorn.Cslu.Config.forWire w).memUnits + v
      let wbNew := biasTransfer32 (Acorn.Cslu.Config.forWire w).baseCfg (getB32 wb0 a) hMeanV (getB32 mh0.wMem idx)
      CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtReplace
        (setB32 wb0 a wbNew,
          { wMem := setB32 mh0.wMem idx .zero
            betaMem := setB32 mh0.betaMem idx
              (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .linear
                (Portable.ln (Acorn.Cslu.Config.forWire w).alphaInitMem) .zero)
            hMem := setB32 mh0.hMem idx .zero
            vMem := setB32 mh0.vMem idx .zero })).val
  have h1 : p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
      Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat p1.2 :=
    Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Acorn.Cslu.MemReadout =>
        p.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat p.2)
      w.iface.maxActions.word.toNat (wb, mh) _ ⟨hWbSz, hWbFin, hMh⟩ fun p _ ⟨ws, wf, hm⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans ws,
          Acorn.Cslu.arrayAll_setB32 wf _ (csluBiasTransfer32_finite w _ _ _),
          ⟨(setB32_size _ _ _).trans hm.wMemSize, Acorn.Cslu.arrayAll_setB32 hm.wMemFinite _ Acorn.Cslu.zero_finite,
            (setB32_size _ _ _).trans hm.betaMemSize,
            Acorn.Cslu.arrayAll_setB32 hm.betaMemBounded _ (csluUpdateBeta32_lin_contains w _ _),
            (setB32_size _ _ _).trans hm.hMemSize, Acorn.Cslu.arrayAll_setB32 hm.hMemFinite _ Acorn.Cslu.zero_finite,
            (setB32_size _ _ _).trans hm.vMemSize, Acorn.Cslu.arrayAll_setB32 hm.vMemNonneg _ Acorn.Cslu.zero_nonnegFinite⟩⟩
  split
  · simp only [CostedWith.op_val]
    have h2 : let q := (foldNatCosted w.iface.maxActions.word.toNat
        (p1.2.wMem, PortableTrig.zero64, urRng)
        fun (arr, s, r) a =>
          let (val, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r
          CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtReplace
            (setB32 arr (a * (Acorn.Cslu.Config.forWire w).memUnits + v) val, s.add (Conversion.widen val), r1)).val
        q.1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 :=
      Acorn.Cslu.foldNatCosted_preserves'
        (fun q : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
          q.1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1)
        _ _ _ ⟨h1.2.2.wMemSize, h1.2.2.wMemFinite⟩ fun q _ ⟨s, f⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 f _ (csluUnifWeight_default_finite _ _)⟩
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun a => a.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite a)
      (Q := fun a =>
        p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat { p1.2 with wMem := a })
      w.iface.maxActions.word.toNat _ _ h2
      (fun a _ ⟨s, f⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 f _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩)
      fun _ h3 => ⟨h1.1, h1.2.1, { h1.2.2 with wMemSize := h3.1, wMemFinite := h3.2 }⟩
  · simp only [CostedWith.op_val]; exact h1

private theorem csluResetRecUnitWeights_wf (cfg : Acorn.Cslu.Config) (v : Nat)
    (rec : Acorn.Cslu.RecState) (rcnt : UInt32) (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec (Acorn.Cslu.resetRecUnitWeightsCosted cfg v rec rcnt).val := by
  unfold Acorn.Cslu.resetRecUnitWeightsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun t : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 ×
        Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      t.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.1 ∧
      t.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.2.1 ∧
      t.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.1 ∧
      t.2.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.2.size = Acorn.Cslu.csluMemSlots)
    (Q := fun t =>
      Acorn.Cslu.WellFormedRec
        { params :=
            { bg := setB32 rec.params.bg v (Acorn.Cslu.initBgForUnit v)
              bv := setB32 rec.params.bv v .zero
              wg := t.1, wv := t.2.1 }
          traces :=
            { eBg := setB32 rec.traces.eBg v .zero
              eBv := setB32 rec.traces.eBv v .zero
              eWg := t.2.2.1, eWv := t.2.2.2.1
              vBg := setB32 rec.traces.vBg v .zero
              vBv := setB32 rec.traces.vBv v .zero
              vWg := t.2.2.2.2.1, vWv := t.2.2.2.2.2.1 }
          dyn :=
            { hCur := setB32 rec.dyn.hCur v .zero
              hPrev := setB32 rec.dyn.hPrev v .zero
              hMean := setB32 rec.dyn.hMean v .zero
              hVar := setB32 rec.dyn.hVar v .zero
              recUtil := setB32 rec.dyn.recUtil v .zero
              recAge := setNat rec.dyn.recAge v 0 }
          wiring :=
            { rec.wiring with
              slotUtil := t.2.2.2.2.2.2.1
              slotAge := t.2.2.2.2.2.2.2
              recResetCnt := Acorn.Cslu.setU32 rec.wiring.recResetCnt v rcnt } })
    cfg.sparseFanIn _ _
    ⟨hR.wgSize, hR.wgFinite, hR.wvSize, hR.wvFinite,
      hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite,
      hR.vWgSize, hR.vWgNonneg, hR.vWvSize, hR.vWvNonneg,
      hR.slotUtilSize, hR.slotUtilNonneg, hR.slotAgeSize⟩
    (fun t _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    fun _ hK => ⟨(setB32_size _ _ _).trans hR.bgSize,
      Acorn.Cslu.arrayAll_setB32 hR.bgBounded _ (Acorn.Cslu.initBgForUnit_contains v),
      (setB32_size _ _ _).trans hR.bvSize,
      Acorn.Cslu.arrayAll_setB32 hR.bvBounded _ Acorn.Cslu.zero_in_csluBvRange,
      hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1,
      (setB32_size _ _ _).trans hR.eBgSize, Acorn.Cslu.arrayAll_setB32 hR.eBgFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.eBvSize, Acorn.Cslu.arrayAll_setB32 hR.eBvFinite _ Acorn.Cslu.zero_finite,
      hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.vBgSize, Acorn.Cslu.arrayAll_setB32 hR.vBgNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.vBvSize, Acorn.Cslu.arrayAll_setB32 hR.vBvNonneg _ Acorn.Cslu.zero_nonnegFinite,
      hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.hCurSize, Acorn.Cslu.arrayAll_setB32 hR.hCurFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hPrevSize, Acorn.Cslu.arrayAll_setB32 hR.hPrevFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hMeanSize, Acorn.Cslu.arrayAll_setB32 hR.hMeanFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hVarSize, Acorn.Cslu.arrayAll_setB32 hR.hVarNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.recUtilSize, Acorn.Cslu.arrayAll_setB32 hR.recUtilNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (csluSetNat_size _ _ _).trans hR.recAgeSize,
      hR.inIdxSize, hR.inIdxLt,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (csluSetU32_size _ _ _).trans hR.recResetCntSize⟩

private theorem csluReloadRecAdaptSlots_wf (cfg : Acorn.Cslu.Config) (v : Nat)
    (rec : Acorn.Cslu.RecState) (prop : Acorn.Cslu.ProposerState)
    (hR : Acorn.Cslu.WellFormedRec rec)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    Acorn.Cslu.WellFormedRec (Acorn.Cslu.reloadRecAdaptSlotsCosted cfg v rec prop).val := by
  unfold Acorn.Cslu.reloadRecAdaptSlotsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun a => a.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll (· < Acorn.Cslu.csluObsIdxCap) a)
    (Q := fun a => Acorn.Cslu.WellFormedRec { rec with wiring := { rec.wiring with inIdx := a } })
    (min cfg.sparseFanIn cfg.adaptSlots) rec.wiring.inIdx _ ⟨hR.inIdxSize, hR.inIdxLt⟩
    (fun a _ ⟨sz, lt⟩ => by
      simp only [csluCostedBind_val]
      have hCand := csluProposerTopMissing_lt prop a (v * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.resetMinProposalScore hTc
      cases hM : (Acorn.Cslu.proposerTopMissingCosted prop a (v * cfg.sparseFanIn)
          cfg.sparseFanIn cfg.proposer.resetMinProposalScore).val with
      | none => simp only [CostedWith.op_val]; exact ⟨sz, lt⟩
      | some ch =>
        rw [hM] at hCand; simp only [CostedWith.op_val]
        exact ⟨(csluSetNat_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setNat lt _ hCand⟩)
    fun _ hIn => { hR with inIdxSize := hIn.1, inIdxLt := hIn.2 }

private theorem csluRecUnitGt_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps state).val := by
  have hCfg := hWf.cfgEq
  unfold Acorn.Cslu.recUnitGtStepCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hRec1 : Acorn.Cslu.WellFormedRec { state.mem with
      dyn := (Acorn.Cslu.updateRecUnitStatsCosted state.cfg w.iface.maxActions.word.toNat
        state.mem state.memHead.wMem state.head.wNl state.cross.gateWMem).val } := by
    unfold Acorn.Cslu.updateRecUnitStatsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
        q.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
        q.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite q.2.1 ∧
        q.2.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite q.2.2.1 ∧
        q.2.2.2.size = Acorn.Cslu.csluMemUnits)
      (Q := fun q =>
        Acorn.Cslu.WellFormedRec
          { state.mem with dyn := { state.mem.dyn with hMean := q.1, hVar := q.2.1, recUtil := q.2.2.1, recAge := q.2.2.2 } })
      state.cfg.memUnits
      (state.mem.dyn.hMean, state.mem.dyn.hVar, state.mem.dyn.recUtil, state.mem.dyn.recAge) _
      ⟨hWf.recWf.hMeanSize, hWf.recWf.hMeanFinite, hWf.recWf.hVarSize, hWf.recWf.hVarNonneg,
        hWf.recWf.recUtilSize, hWf.recWf.recUtilNonneg, hWf.recWf.recAgeSize⟩
      (fun q _ h => by
        simp only [csluCostedBind_val, CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admit32_finite _),
          (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (setB32_size _ _ _).trans h.2.2.2.2.1,
          Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
      fun _ hD => { hWf.recWf with
        hMeanSize := hD.1, hMeanFinite := hD.2.1, hVarSize := hD.2.2.1, hVarNonneg := hD.2.2.2.1,
        recUtilSize := hD.2.2.2.2.1, recUtilNonneg := hD.2.2.2.2.2.1, recAgeSize := hD.2.2.2.2.2.2 }
  split
  · simp only [CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun q : Array Binary32 × Acorn.Cslu.MemReadout × Acorn.Cslu.RecState =>
        q.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite q.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat q.2.1 ∧ Acorn.Cslu.WellFormedRec q.2.2)
      (Q := fun q =>
        Acorn.Cslu.WellFormedState w
          { state with head := { state.head with wBias := q.1 }, memHead := q.2.1, mem := q.2.2 })
      2 (state.head.wBias, state.memHead, { state.mem with dyn := _ }) _
      ⟨hWf.headWf.wBiasSize, hWf.headWf.wBiasFinite, hWf.memHeadWf, hRec1⟩
      (fun (wb, mh, rCur) _ ⟨hWbSz, hWbFin, hMh, hR⟩ => by
        simp only [csluCostedBind_val]
        cases (Acorn.Cslu.findDeadRecVictimCosted Acorn.Cslu.defaultCsluOps state.cfg rCur.dyn _).val with
        | none => simp only [CostedWith.op_val]; exact ⟨hWbSz, hWbFin, hMh, hR⟩
        | some v =>
          unfold Acorn.Cslu.recResetUnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          have hRo := fun hm rng => csluResetRecUnitReadout_wf w v hm rng wb mh hWbSz hWbFin hMh
          have hWts := fun rc => csluResetRecUnitWeights_wf state.cfg v rCur rc hR
          have hRel := fun rc => csluReloadRecAdaptSlots_wf state.cfg v _ state.prop (hWts rc) hWf.propWf.topChansLt
          rw [hCfg]
          exact ⟨(hRo _ _).1, (hRo _ _).2.1, (hRo _ _).2.2, hCfg ▸ hRel _⟩)
      fun _ hLoop => { hWf with
        headWf := { hWf.headWf with wBiasSize := hLoop.1, wBiasFinite := hLoop.2.1 }
        memHeadWf := hLoop.2.2.1
        recWf := hLoop.2.2.2 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hRec1 }

private theorem csluStepCorePostLearn_wf (w : Acorn.Wire.WireInterface)
    (st2 : Acorn.Cslu.CsluState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hWf2 : Acorn.Cslu.WellFormedState w st2)
    (hObsWf : obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite obs)
    (hHNextWf : fwdHNext.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite fwdHNext)
    (hBankWf : feats.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite feats ∧
      pPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite pPre ∧
      qPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite qPre)
    (hQActFin : qAct.Finite) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        w st2 obs fwdG fwdV fwdHNext feats pPre qPre action qAct).val.2 := by
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [csluCostedBind_val, CostedWith.op_val]
  let rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem obs
    fwdG fwdV fwdHNext).val
  let gBcast := (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  have hRec3 : Acorn.Cslu.WellFormedRec rec3 := by
    dsimp only [rec3]; rw [hWf2.cfgEq]
    exact csluRecAdvanceTraces_wf w st2.mem obs fwdG fwdV fwdHNext hWf2.recWf hHNextWf.1 hHNextWf.2
  have hProp3 : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop obs gBcast).val := by
    rw [hWf2.cfgEq]
    exact csluProposerAdvanceTraces_wf w st2.prop obs gBcast hWf2.propWf
  have hStats3 : Acorn.Cslu.WellFormedStats
      (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl feats rec3.dyn.hCur st2.stats).val := by
    rw [hWf2.cfgEq]
    exact csluUpdateBankUtilities_wf w st2.head.wNl feats rec3.dyn.hCur st2.stats hWf2.statsWf
  let st3 : Acorn.Cslu.CsluState w :=
    { st2 with
      mem := rec3
      prop := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop obs gBcast).val
      stats := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl feats rec3.dyn.hCur st2.stats).val
      stepCount := st2.stepCount + 1 }
  have hWf3 : Acorn.Cslu.WellFormedState w st3 :=
    { hWf2 with recWf := hRec3, propWf := hProp3, statsWf := hStats3 }
  have hP0 := csluRunBankGtPool_wf w st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false hWf3
  let st4 : Acorn.Cslu.CsluState w :=
    { (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2)
        st3.gtAccrualP0 false).val.1 with
      gtAccrualP0 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
        (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val.2.1 }
  have hWf4 : Acorn.Cslu.WellFormedState w st4 := { hP0.1 with gtP0Finite := hP0.2 }
  have hP1 := csluRunBankGtPool_wf w st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true hWf4
  let st5 : Acorn.Cslu.CsluState w :=
    { (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
        (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.1 with
      gtAccrualP1 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4
        (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
        st4.gtAccrualP1 true).val.2.1 }
  have hWf5 : Acorn.Cslu.WellFormedState w st5 := { hP1.1 with gtP1Finite := hP1.2 }
  have hWf6 := csluRecSlotAndCrossGt_wf w st5 hWf5
  have hWf7 := csluRecUnitGt_wf w (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val hWf6
  have hZeroMask : ∀ (rep? : Option Nat) (a b c : Array Binary32),
      a.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite a ∧
      b.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite b ∧
      c.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite c →
      let t := match rep? with
        | none => (a, b, c)
        | some u => (setB32 a u .zero, setB32 b u .zero, setB32 c u .zero)
      t.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.2.2 := by
    intro rep? a b c ⟨s1, f1, s2, f2, s3, f3⟩
    cases rep? with
    | none => exact ⟨s1, f1, s2, f2, s3, f3⟩
    | some u =>
      exact ⟨(setB32_size _ _ _).trans s1, Acorn.Cslu.arrayAll_setB32 f1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans s2, Acorn.Cslu.arrayAll_setB32 f2 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans s3, Acorn.Cslu.arrayAll_setB32 f3 _ Acorn.Cslu.zero_finite⟩
  have hM1 := hZeroMask
    (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val.2.2
    feats pPre qPre hBankWf
  have hM2 := hZeroMask
    (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.2.2
    _ _ _ hM1
  exact { hWf7 with
    prevWf := ⟨hObsWf.1, hObsWf.2, hM2.1, hM2.2.1, hM2.2.2.1, hM2.2.2.2.1,
      hM2.2.2.2.2.1, hM2.2.2.2.2.2, hQActFin, hWf7.recWf.hCurSize, hWf7.recWf.hCurFinite⟩ }

theorem csluOr2Or3Init_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    CsluOr2Or3WellFormed w (csluOr2Or3Init w seed) := by
  unfold csluOr2Or3Init csluOr2Or3InitCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact ⟨Acorn.Cslu.csluWireInit_wellFormed w seed, or2Init_wellFormed w seed, or3Init_wellFormed w⟩

theorem csluOr2Or3Step_preserves_wf (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) :
    CsluOr2Or3WellFormed w (csluOr2Or3Step w state percept).2 ∧
    (csluOr2Or3Step w state percept).2.or2.base.stepIdx = satIncU64 state.or2.base.stepIdx ∧
    (csluOr2Or3Step w state percept).2.or3.fifo.stepIdx = satIncU64 state.or3.fifo.stepIdx := by
  have hCfg := hWf.csluWf.cfgEq
  have h23 := csluOr2Or3Step_preserves_or2_or3_wf w state percept hWf.or2Wf hWf.or3Wf
  refine ⟨⟨?_, h23.1, h23.2.1⟩, h23.2.2.1, h23.2.2.2⟩
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let or2Pre := (or2PreLearnCosted (Or2Config.forWire w) state.or2 percept.obs).val
  let rew := csluOr2Or3ComputeRewCtx w state.cslu
    (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)
  let fwd := (csluForwardStageCosted w state.cslu percept.obs).val
  let qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
  let pre := (or3PrePlanCosted (Or3Config.forWire w) state.or3 or2Pre.1.chan
    or2Pre.1.prev.prevToks or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf).val
  let sel := (csluOr2Or3SelectStageCosted w state.cslu pre.qVals qMf percept.available).val
  have hFwdWf :
      (fwd.obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite fwd.obs) ∧
      (fwd.fwdHNext.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite fwd.fwdHNext) ∧
      (fwd.feats.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.feats ∧
       fwd.pPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.pPre ∧
       fwd.qPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.qPre) ∧
      (fwd.qBase.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite fwd.qBase) := by
    dsimp only [fwd]
    unfold csluForwardStageCosted
    simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
      state.cslu.cfg.baseCfg percept.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg
      state.cslu.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state.cslu obs
      fwdRec.2.2).val
    have hObs : obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite obs := by
      dsimp only [obs]; rw [hCfg]; exact csluEncodeObs_wf w percept.obs
    have hRec := csluRecForward_wf state.cslu.cfg state.cslu.mem obs (by rw [hCfg]; rfl)
    have hBank := csluForwardBank_wf state.cslu obs fwdRec.2.2 (by rw [hCfg]; rfl)
    have hQ := csluEvalQValues_wf state.cslu obs fwdB.1 fwdRec.2.2
    exact ⟨hObs, ⟨hRec.2.2.2.2.1, hRec.2.2.2.2.2⟩, hBank, hQ⟩
  have hQMfFin : Or2ArrayAll Binary32.Finite qMf :=
    (addAllocQ_size_and_finite w or2Pre.1 or2Pre.2.curFeats fwd.qBase
      hFwdWf.2.2.2.1 hFwdWf.2.2.2.2).2
  have hSelWf : sel.rng1 ≠ .zero ∧ sel.qMfAct.Finite := by
    dsimp only [sel]
    unfold csluOr2Or3SelectStageCosted
    simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨csluSelectActionRaw_rng_nonzero _ _ _ _ state.cslu.actRng hWf.csluWf.rngNonzero,
      getB32_prop hQMfFin (by decide) _⟩
  have hWf1 : Acorn.Cslu.WellFormedState w { state.cslu with actRng := sel.rng1 } :=
    { hWf.csluWf with rngNonzero := hSelWf.1 }
  have hCslu2Wf :
      Acorn.Cslu.WellFormedState w
        (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1 := by
    unfold csluOr2Or3LearnStageCosted
    cases hPrev : state.cslu.prev with
    | none =>
      simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      exact { hWf1 with prevWf := trivial }
    | some pr =>
      simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      unfold Acorn.Cslu.learnFromPrevCsluCosted
      simp only [csluCostedBind_val, CostedWith.op_val]
      have hSig : NonnegFinite rew.sigmaR' := by
        dsimp only [rew]
        unfold csluOr2Or3ComputeRewCtx
        rw [hPrev, hCfg]
        exact csluApplyRewNorm_nonnegFinite w state.cslu.sigmaR _ hWf.csluWf.sigmaRNonneg
      have hRo := fun td => csluUpdateReadout_wf w state.cslu.head state.cslu.memHead pr td
        hWf.csluWf.headWf hWf.csluWf.memHeadWf
      have hBk := fun td => csluUpdateBankBackprop_wf w state.cslu.sparse state.cslu.cross
        state.cslu.head.wNl pr td hWf.csluWf.sparseWf hWf.csluWf.crossWf
      have hRc := fun jPrev td => csluRecLearn_wf w state.cslu.mem jPrev td hWf.csluWf.recWf
      have hPr := fun td => csluProposerUpdateLearn_wf w state.cslu.prop pr.base.action.val td
        pr.base.obs hWf.csluWf.propWf
      rw [hCfg]
      exact { hWf1 with
        cfgEq := rfl
        sigmaRNonneg := hSig
        sparseWf := (hBk _).1
        crossWf := (hBk _).2
        headWf := (hRo _).1
        memHeadWf := (hRo _).2
        recWf := hRc _ _
        propWf := hPr _
        prevWf := hPrev ▸ hWf.csluWf.prevWf }
  have hCslu3Wf :
      Acorn.Cslu.WellFormedState w
        { (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
            w (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1
            fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre
            sel.action sel.qMfAct).val.2 with cfg := state.cslu.cfg } := by
    have hPost := csluStepCorePostLearn_wf w
      (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1
      fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre
      sel.action sel.qMfAct hCslu2Wf hFwdWf.1 hFwdWf.2.1 hFwdWf.2.2.1 hSelWf.2
    exact { hPost with cfgEq := hCfg }
  exact hCslu3Wf

@[expose] def Or3DiscCoreEq (d1 d2 : Or3DiscoverState) : Prop :=
  d1.ctrl = d2.ctrl ∧
  d1.evtO = d2.evtO ∧
  d1.evtE = d2.evtE ∧
  d1.evtGen = d2.evtGen ∧
  d1.prevPolicyPi = d2.prevPolicyPi ∧
  d1.trTag = d2.trTag ∧
  d1.trGen = d2.trGen ∧
  d1.trPred = d2.trPred ∧
  d1.trLru = d2.trLru ∧
  d1.naTag = d2.naTag ∧
  d1.naGen = d2.naGen ∧
  d1.naPred = d2.naPred ∧
  d1.naLru = d2.naLru ∧
  d1.ctrlChans = d2.ctrlChans ∧
  d1.activeSetHash = d2.activeSetHash

@[expose] def rebuildCtrlChansV24 (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (ctrl : Array Or3CtrlChan) (activeSetHash : UInt64) :
    Array Or3CtrlChan × Array UInt16 × UInt64 × Bool :=
  let nBound := min cMax or2NChans.toNat
  let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
  let tauSq64 := or2Mul64 tauCh64 tauCh64
  let halfTau64 := or2Mul64 (or2Widen or3ItoKappa) tauCh64
  let stayHi64 := or2Widen or3DetThresh
  let stayLo64 := or2Widen or3EvtEps
  let res := foldNat nBound (ctrl, Array.mkEmpty nBound, (0 : UInt64)) fun acc s =>
    let (curCtrl, curList, curHash) := acc
    let oc := getChan or2Chans s
    let c := getCtrlChan curCtrl s
    if !oc.valid || oc.gen == 0 then
      (setCtrlChan curCtrl s { c with inState := false }, curList, curHash)
    else if c.gen != oc.gen then
      (setCtrlChan curCtrl s { Or3CtrlChan.empty with gen := oc.gen }, curList, curHash)
    else
      let c' := updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64
      let list' := if c'.inState then curList.push s.toUInt16 else curList
      let hash' := if c'.inState then curHash ^^^ ctrlChanHashPart oc.chId else curHash
      (setCtrlChan curCtrl s c', list', hash')
  (res.1, res.2.1, res.2.2, res.2.2 != activeSetHash)

private theorem ite_false_eq_true.{u} {α : Sort u} (a b : α) :
    (if false = true then a else b) = b := by
  simp

private theorem ite_true_eq_true.{u} {α : Sort u} (a b : α) :
    (if true = true then a else b) = a := by
  simp

private theorem costed_ite_false {S α : Type} (t f : Unit → CostedWith S α) :
    (CostedWith.ite (false = true) t f).val = (f ()).val := by
  rw [CostedWith.ite_val, ite_false_eq_true]

private theorem costed_ite_true {S α : Type} (t f : Unit → CostedWith S α) :
    (CostedWith.ite (true = true) t f).val = (t ()).val := by
  rw [CostedWith.ite_val, ite_true_eq_true]

private theorem or3FoldNatRec_stage0_rebuild_eq
    (actCount : Nat) (or2Chans : Array Or2ChanInfo)
    (tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 tauSqScaled64 : Binary64) :
    ∀ (rem i : Nat) (acc : CtrlRebuildAcc)
      (vAcc : Array Or3CtrlChan × Array UInt16 × UInt64),
      acc.ctrl = vAcc.1 →
      acc.ctrlChans = vAcc.2.1 →
      acc.newHash = vAcc.2.2 →
      let res :=
        (or3FoldNatRecCosted rem i acc fun acc s =>
          let { ctrl := curCtrl, ctrlChans := curList, newHash := curHash, aut := curAut } := acc
          let oc := getChan or2Chans s
          let c := getCtrlChan curCtrl s
          CostedWith.ite (!oc.valid || oc.gen == 0)
            (fun _ =>
              CostedWith.op .ctrlRebuild
                { ctrl := setCtrlChan curCtrl s { c with inState := false }
                  ctrlChans := curList
                  newHash := curHash
                  aut := curAut })
            (fun _ =>
              CostedWith.ite (c.gen != oc.gen)
                (fun _ =>
                  CostedWith.bind (resetAutSlotCosted actCount s oc.gen curAut) fun autR =>
                    CostedWith.op .ctrlRebuild
                      { ctrl := setCtrlChan curCtrl s { Or3CtrlChan.empty with gen := oc.gen }
                        ctrlChans := curList
                        newHash := curHash
                        aut := autR })
                (fun _ =>
                  let c' := updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64
                  let ctrl' := setCtrlChan curCtrl s c'
                  CostedWith.ite false
                    (fun _ =>
                      let { autChg := chg, autPTries := pt, autQRev := qr,
                            autRTries := rt, autAdm := adm, autGen := gen } := curAut
                      let aBase := s * actCount
                      CostedWith.bind
                        (CostedWith.ite c'.inState
                          (fun _ => evalAutChanCosted actCount aBase autNEffMax tauSqScaled64 chg pt qr rt adm)
                          (fun _ => clearAutAdmSlotCosted actCount aBase adm))
                        fun autEval =>
                          let (adm', autActive) := autEval
                          let inGraph := c'.inState && autActive
                          let list' := if inGraph then curList.push s.toUInt16 else curList
                          let hash' := if inGraph then curHash ^^^ ctrlChanHashPart oc.chId else curHash
                          CostedWith.op .ctrlRebuild
                            { ctrl := ctrl'
                              ctrlChans := list'
                              newHash := hash'
                              aut := ⟨chg, pt, qr, rt, adm', gen⟩ })
                    (fun _ =>
                      let list' := if c'.inState then curList.push s.toUInt16 else curList
                      let hash' := if c'.inState then curHash ^^^ ctrlChanHashPart oc.chId else curHash
                      CostedWith.op .ctrlRebuild
                        { ctrl := ctrl'
                          ctrlChans := list'
                          newHash := hash'
                          aut := curAut })))).val
      let vRes :=
        foldNatRec rem i vAcc fun acc s =>
          let (curCtrl, curList, curHash) := acc
          let oc := getChan or2Chans s
          let c := getCtrlChan curCtrl s
          if !oc.valid || oc.gen == 0 then
            (setCtrlChan curCtrl s { c with inState := false }, curList, curHash)
          else if c.gen != oc.gen then
            (setCtrlChan curCtrl s { Or3CtrlChan.empty with gen := oc.gen }, curList, curHash)
          else
            let c' := updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64
            let list' := if c'.inState then curList.push s.toUInt16 else curList
            let hash' := if c'.inState then curHash ^^^ ctrlChanHashPart oc.chId else curHash
            (setCtrlChan curCtrl s c', list', hash')
      res.ctrl = vRes.1 ∧ res.ctrlChans = vRes.2.1 ∧ res.newHash = vRes.2.2
  | 0, _, _, _, h1, h2, h3 => by
    unfold or3FoldNatRecCosted foldNatRec
    rw [CostedWith.op_val]
    exact ⟨h1, h2, h3⟩
  | rem + 1, i, acc, vAcc, h1, h2, h3 => by
    unfold or3FoldNatRecCosted foldNatRec
    rw [CostedWith.charge_val, or3CostedBind_val]
    rcases acc with ⟨curCtrl, curList, curHash, curAut⟩
    rcases vAcc with ⟨vCtrl, vList, vHash⟩
    dsimp only at h1 h2 h3 ⊢
    subst h1; subst h2; subst h3
    rw [CostedWith.ite_val]
    cases hInv : (!((getChan or2Chans i).valid) || ((getChan or2Chans i).gen == 0))
    · rw [ite_false_eq_true, ite_false_eq_true, CostedWith.ite_val]
      cases hGen : ((getCtrlChan curCtrl i).gen != (getChan or2Chans i).gen)
      · rw [ite_false_eq_true, ite_false_eq_true, CostedWith.ite_val,
            ite_false_eq_true, CostedWith.op_val]
        exact or3FoldNatRec_stage0_rebuild_eq actCount or2Chans
          tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 tauSqScaled64 rem (i + 1) _ _ rfl rfl rfl
      · rw [ite_true_eq_true, ite_true_eq_true, or3CostedBind_val, CostedWith.op_val]
        exact or3FoldNatRec_stage0_rebuild_eq actCount or2Chans
          tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 tauSqScaled64 rem (i + 1) _ _ rfl rfl rfl
    · rw [ite_true_eq_true, ite_true_eq_true, CostedWith.op_val]
      exact or3FoldNatRec_stage0_rebuild_eq actCount or2Chans
        tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 tauSqScaled64 rem (i + 1) _ _ rfl rfl rfl

theorem rebuildCtrlChans_stage0_exact_nonregression (actCount : Nat)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16) (disc : Or3DiscoverState)
    (hStage0 : disc.everOverflowed = false) :
    let rb := (rebuildCtrlChansCosted actCount or2Chans or2NChans disc).val
    let v24 := rebuildCtrlChansV24 or2Chans or2NChans disc.ctrl disc.activeSetHash
    rb.1.ctrl = v24.1 ∧
    rb.1.ctrlChans = v24.2.1 ∧
    rb.1.activeSetHash = v24.2.2.1 ∧
    rb.2 = v24.2.2.2 ∧
    rb.1.everOverflowed = false ∧
    rb.1.evtO = disc.evtO ∧
    rb.1.evtE = disc.evtE ∧
    rb.1.evtGen = disc.evtGen ∧
    rb.1.prevPolicyPi = disc.prevPolicyPi ∧
    rb.1.trTag = disc.trTag ∧
    rb.1.trGen = disc.trGen ∧
    rb.1.trPred = disc.trPred ∧
    rb.1.trLru = disc.trLru ∧
    rb.1.naTag = disc.naTag ∧
    rb.1.naGen = disc.naGen ∧
    rb.1.naPred = disc.naPred ∧
    rb.1.naLru = disc.naLru := by
  dsimp only
  unfold rebuildCtrlChansCosted rebuildCtrlChansV24
  rw [or3CostedBind_val, CostedWith.op_val]
  rcases disc with ⟨ctrl, evtO, evtE, evtGen, prevPolicyPi,
    trTag, trGen, trPred, trLru, naTag, naGen, naPred, naLru,
    ctrlChans, activeSetHash, everOverflowed,
    autChg, autPTries, autQRev, autRTries, autAdm, autGen⟩
  dsimp only at hStage0 ⊢
  subst hStage0
  unfold or3FoldNatCosted foldNat
  have hEq := or3FoldNatRec_stage0_rebuild_eq actCount or2Chans
    (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat)))
    (or2Mul64 (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat)))
      (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat))))
    (or2Mul64 (or2Widen or3ItoKappa) (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat))))
    (or2Widen or3DetThresh) (or2Widen or3EvtEps)
    (or2Mul64 (or2Mul64 (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat)))
      (bonferroniThreshold64 (2 * max 2 (min cMax or2NChans.toNat)))) autScale30)
    (min cMax or2NChans.toNat) 0
    ⟨ctrl, Array.mkEmpty (min cMax or2NChans.toNat), 0,
      ⟨autChg, autPTries, autQRev, autRTries, autAdm, autGen⟩⟩
    (ctrl, Array.mkEmpty (min cMax or2NChans.toNat), 0)
    rfl rfl rfl
  refine ⟨hEq.1, hEq.2.1, hEq.2.2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hEq.2.2]

private theorem updateOneStateChan_core_indep (cfg : Or3Config) (or2Chans : Array Or2ChanInfo)
    (stepIdx : UInt64) (pa : Nat) (lu64 om64 : Binary64)
    (d1 d2 : Or3DiscoverState) (sc : PrevTokScratch) (ct : Or2PrevTok)
    (hCore : Or3DiscCoreEq d1 d2) :
    let r1 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 ⟨d1, sc⟩ ct).val
    let r2 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 ⟨d2, sc⟩ ct).val
    Or3DiscCoreEq r1.disc r2.disc ∧
    r1.scratch = r2.scratch ∧
    r1.disc.everOverflowed = d1.everOverflowed ∧
    r2.disc.everOverflowed = d2.everOverflowed := by
  rcases d1 with ⟨ctrl1, eo1, ee1, eg1, pi1, tt1, tg1, tp1, tl1, nt1, ng1, np1, nl1, cc1, ah1,
    ov1, ac1, apt1, aqr1, art1, aa1, ag1⟩
  rcases d2 with ⟨ctrl2, eo2, ee2, eg2, pi2, tt2, tg2, tp2, tl2, nt2, ng2, np2, nl2, cc2, ah2,
    ov2, ac2, apt2, aqr2, art2, aa2, ag2⟩
  rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold updateOneStateChanCosted
  dsimp only
  cases hSkip : (decide (cMax ≤ ct.slot.toNat) || decide (cfg.actCount ≤ pa) ||
      !getBool sc.prevPresent ct.slot.toNat || !(getChan or2Chans ct.slot.toNat).valid ||
      (getChan or2Chans ct.slot.toNat).gen == 0)
  · rw [costed_ite_false, costed_ite_false]
    cases hRst : ((getCtrlChan ctrl1 ct.slot.toNat).gen != (getChan or2Chans ct.slot.toNat).gen)
    · rw [costed_ite_false, costed_ite_false,
          or3CostedBind_val, or3CostedBind_val, CostedWith.op_val,
          or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl⟩
    · rw [costed_ite_true, costed_ite_true,
          or3CostedBind_val, or3CostedBind_val, CostedWith.op_val,
          or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl⟩
  · rw [costed_ite_true, costed_ite_true, CostedWith.op_val, CostedWith.op_val]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩

private theorem updateStateChannels_loop_indep (cfg : Or3Config) (or2Chans : Array Or2ChanInfo)
    (curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat) (lu64 om64 : Binary64) :
    ∀ (rem i : Nat) (a1 a2 : StateChanLoopAcc),
      Or3DiscCoreEq a1.disc a2.disc →
      a1.scratch = a2.scratch →
      let r1 := (or3FoldNatRecCosted rem i a1 fun acc k =>
        updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc (getTok curToks k)).val
      let r2 := (or3FoldNatRecCosted rem i a2 fun acc k =>
        updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc (getTok curToks k)).val
      Or3DiscCoreEq r1.disc r2.disc ∧
      r1.scratch = r2.scratch ∧
      r1.disc.everOverflowed = a1.disc.everOverflowed ∧
      r2.disc.everOverflowed = a2.disc.everOverflowed
  | 0, _, _, _, hCore, hSc => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.op_val, CostedWith.op_val]
    exact ⟨hCore, hSc, rfl, rfl⟩
  | rem + 1, i, a1, a2, hCore, hSc => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, CostedWith.charge_val, or3CostedBind_val, or3CostedBind_val]
    rcases a1 with ⟨d1, sc1⟩
    rcases a2 with ⟨d2, sc2⟩
    dsimp only at hCore hSc ⊢
    subst hSc
    have hStep := updateOneStateChan_core_indep cfg or2Chans stepIdx pa lu64 om64 d1 d2 sc1
      (getTok curToks i) hCore
    have hRec := updateStateChannels_loop_indep cfg or2Chans curToks stepIdx pa lu64 om64
      rem (i + 1) _ _ hStep.1 hStep.2.1
    exact ⟨hRec.1, hRec.2.1, hRec.2.2.1.trans hStep.2.2.1, hRec.2.2.2.trans hStep.2.2.2⟩

theorem updateStateChannels_stage0_exact_nonregression (cfg : Or3Config)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (d1 d2 : Or3DiscoverState)
    (hCore : Or3DiscCoreEq d1 d2)
    (hS1 : d1.everOverflowed = false) (hS2 : d2.everOverflowed = false) :
    let u1 := (updateStateChannelsCosted cfg or2Chans or2NChans prevToks curToks stepIdx pa d1).val
    let u2 := (updateStateChannelsCosted cfg or2Chans or2NChans prevToks curToks stepIdx pa d2).val
    Or3DiscCoreEq u1.1 u2.1 ∧
    u1.2 = u2.2 ∧
    u1.1.everOverflowed = false ∧
    u2.1.everOverflowed = false := by
  dsimp only
  unfold updateStateChannelsCosted
  rw [CostedWith.ite_val, CostedWith.ite_val]
  split
  · rw [CostedWith.op_val, CostedWith.op_val]
    exact ⟨hCore, rfl, hS1, hS2⟩
  · simp only [or3CostedBind_val]
    unfold or3FoldNatCosted
    have hLoop := updateStateChannels_loop_indep cfg or2Chans curToks stepIdx pa
      (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
      curToks.size 0 ⟨d1, (buildPrevTokScratchCosted prevToks).val⟩
      ⟨d2, (buildPrevTokScratchCosted prevToks).val⟩ hCore rfl
    have hOv1 : (or3FoldNatRecCosted curToks.size 0
      (StateChanLoopAcc.mk d1 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
        updateOneStateChanCosted cfg or2Chans stepIdx pa
          (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
          (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
          acc (getTok curToks k)).val.disc.everOverflowed = false :=
      hLoop.2.2.1.trans hS1
    have hOv2 : (or3FoldNatRecCosted curToks.size 0
      (StateChanLoopAcc.mk d2 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
        updateOneStateChanCosted cfg or2Chans stepIdx pa
          (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
          (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
          acc (getTok curToks k)).val.disc.everOverflowed = false :=
      hLoop.2.2.2.trans hS2
    have hRb1 := rebuildCtrlChans_stage0_exact_nonregression cfg.actCount or2Chans or2NChans _ hOv1
    have hRb2 := rebuildCtrlChans_stage0_exact_nonregression cfg.actCount or2Chans or2NChans _ hOv2
    have hV24Eq :
        rebuildCtrlChansV24 or2Chans or2NChans
          (or3FoldNatRecCosted curToks.size 0
            (StateChanLoopAcc.mk d1 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
              updateOneStateChanCosted cfg or2Chans stepIdx pa
                (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
                (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
                acc (getTok curToks k)).val.disc.ctrl
          (or3FoldNatRecCosted curToks.size 0
            (StateChanLoopAcc.mk d1 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
              updateOneStateChanCosted cfg or2Chans stepIdx pa
                (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
                (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
                acc (getTok curToks k)).val.disc.activeSetHash =
        rebuildCtrlChansV24 or2Chans or2NChans
          (or3FoldNatRecCosted curToks.size 0
            (StateChanLoopAcc.mk d2 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
              updateOneStateChanCosted cfg or2Chans stepIdx pa
                (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
                (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
                acc (getTok curToks k)).val.disc.ctrl
          (or3FoldNatRecCosted curToks.size 0
            (StateChanLoopAcc.mk d2 (buildPrevTokScratchCosted prevToks).val) fun acc k =>
              updateOneStateChanCosted cfg or2Chans stepIdx pa
                (or2Widen (or2AdmitNonneg32 cfg.lambdaU))
                (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 cfg.lambdaU)))
                acc (getTok curToks k)).val.disc.activeSetHash := by
      rw [hLoop.1.1, hLoop.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      hRb1.2.2.2.2.1, hRb2.2.2.2.2.1⟩
    · rw [hRb1.1, hRb2.1, hV24Eq]
    · rw [hRb1.2.2.2.2.2.1, hRb2.2.2.2.2.2.1, hLoop.1.2.1]
    · rw [hRb1.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.1, hLoop.1.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRb2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLoop.1.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hRb2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hLoop.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hRb1.2.1, hRb2.2.1, hV24Eq]
    · rw [hRb1.2.2.1, hRb2.2.2.1, hV24Eq]
    · rw [hRb1.2.2.2.1, hRb2.2.2.2.1, hV24Eq]

theorem stage0_exact_nonregression (cfg : Or3Config) (st1 st2 : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (hCore : Or3DiscCoreEq st1.disc st2.disc)
    (hNodes : st1.nodes = st2.nodes) (hEdges : st1.edges = st2.edges) (hFifo : st1.fifo = st2.fifo)
    (hS1 : st1.disc.everOverflowed = false) (hS2 : st2.disc.everOverflowed = false) :
    let p1 := (or3PrePlanCosted cfg st1 chan prevToks cur hasPrev pa rewNorm qMf).val
    let p2 := (or3PrePlanCosted cfg st2 chan prevToks cur hasPrev pa rewNorm qMf).val
    p1.qVals = p2.qVals ∧
    p1.planActive = p2.planActive ∧
    p1.curNode = p2.curNode ∧
    p1.state.nodes = p2.state.nodes ∧
    p1.state.edges = p2.state.edges ∧
    p1.state.fifo = p2.state.fifo ∧
    Or3DiscCoreEq p1.state.disc p2.state.disc ∧
    p1.state.disc.everOverflowed = p2.state.disc.everOverflowed ∧
    (p1.state.nodes.diagNodeEvictions = 0 →
      (∀ zKey,
        let s1 := (CostedWith.ite (hasPrev && st1.fifo.stepIdx != 0)
          (fun _ =>
            CostedWith.bind
              (updateStateChannelsCosted cfg chan.chans chan.nChans prevToks cur.curToks
                st1.fifo.stepIdx pa st1.disc)
              fun (disc1, hashChanged) =>
                CostedWith.ite hashChanged
                  (fun _ =>
                    CostedWith.bind (resetGraphCosted cfg st1.nodes st1.edges st1.fifo) fun rst =>
                      CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                  (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st1.nodes st1.edges st1.fifo)))
          (fun _ => CostedWith.op .scalarOp st1)).val
        (findOrAllocNodeCosted cfg s1.nodes s1.edges s1.fifo.stepIdx zKey).val.nodes.diagNodeEvictions = 0) →
      p1.state.disc.everOverflowed = false) := by
  rcases st1 with ⟨d1, n1, e1, f1⟩
  rcases st2 with ⟨d2, n2, e2, f2⟩
  dsimp only at hCore hNodes hEdges hFifo hS1 hS2 ⊢
  subst hNodes; subst hEdges; subst hFifo
  unfold or3PrePlanCosted
  simp only [or3CostedBind_val]
  let mkSt1 := fun (d : Or3DiscoverState) =>
    (CostedWith.ite (hasPrev && f1.stepIdx != 0)
      (fun _ =>
        CostedWith.bind
          (updateStateChannelsCosted cfg chan.chans chan.nChans prevToks cur.curToks f1.stepIdx pa d)
          fun (disc1, hashChanged) =>
            CostedWith.ite hashChanged
              (fun _ =>
                CostedWith.bind (resetGraphCosted cfg n1 e1 f1) fun rst =>
                  CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 n1 e1 f1)))
      (fun _ => CostedWith.op .scalarOp (Or3State.mk d n1 e1 f1))).val
  have hSt1 : Or3DiscCoreEq (mkSt1 d1).disc (mkSt1 d2).disc ∧
      (mkSt1 d1).nodes = (mkSt1 d2).nodes ∧
      (mkSt1 d1).edges = (mkSt1 d2).edges ∧
      (mkSt1 d1).fifo = (mkSt1 d2).fifo ∧
      (mkSt1 d1).disc.everOverflowed = false ∧
      (mkSt1 d2).disc.everOverflowed = false := by
    dsimp only [mkSt1]
    rw [CostedWith.ite_val, CostedWith.ite_val]
    split
    · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.ite_val, CostedWith.ite_val]
      have hUpd := updateStateChannels_stage0_exact_nonregression cfg chan.chans chan.nChans
        prevToks cur.curToks f1.stepIdx pa d1 d2 hCore hS1 hS2
      rw [hUpd.2.1]
      split
      · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val, CostedWith.op_val]
        exact ⟨hUpd.1, rfl, rfl, rfl, hUpd.2.2.1, hUpd.2.2.2⟩
      · rw [CostedWith.op_val, CostedWith.op_val]
        exact ⟨hUpd.1, rfl, rfl, rfl, hUpd.2.2.1, hUpd.2.2.2⟩
    · rw [CostedWith.op_val, CostedWith.op_val]
      exact ⟨hCore, rfl, rfl, rfl, hS1, hS2⟩
  change
    let s1 := mkSt1 d1
    let s2 := mkSt1 d2
    let p1 := (CostedWith.ite s1.disc.ctrlChans.isEmpty
      (fun _ => CostedWith.op .scalarOp (Or3PrePlanOut.mk s1 qMf false 0))
      (fun _ =>
        CostedWith.bind
          (computeStateKeyCosted chan.chans s1.disc.ctrl cur.curPresent cur.curSlotVal
            s1.disc.ctrlChans s1.disc.activeSetHash)
          fun zKey =>
            CostedWith.bind (findOrAllocNodeCosted cfg s1.nodes s1.edges s1.fifo.stepIdx zKey) fun na =>
              let d1' :=
                if !s1.disc.everOverflowed && na.nodes.diagNodeEvictions != 0 then
                  { s1.disc with everOverflowed := true }
                else s1.disc
              CostedWith.bind
                (CostedWith.ite (hasPrev && f1.stepIdx != 0)
                  (fun _ =>
                    CostedWith.bind (updatePlannerCosted cfg na.nodes na.edges s1.fifo na.node rewNorm)
                      fun pl =>
                        CostedWith.ite pl.wasReset
                          (fun _ =>
                            CostedWith.bind
                              (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey)
                              fun na2 =>
                                let d2' :=
                                  if !d1'.everOverflowed && na2.nodes.diagNodeEvictions != 0 then
                                    { d1' with everOverflowed := true }
                                  else d1'
                                CostedWith.op .scalarOp
                                  (Or3State.mk d2' na2.nodes na2.edges pl.fifo, na2.node))
                          (fun _ =>
                            CostedWith.op .scalarOp
                              (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
                  (fun _ =>
                    CostedWith.op .scalarOp (Or3State.mk d1' na.nodes na.edges s1.fifo, na.node)))
                fun (st2, curNode) =>
                  CostedWith.bind
                    (overlayPlanAndExpCosted cfg st2.nodes st2.edges st2.fifo.stepIdx curNode
                      cur.curScal qMf)
                    fun qOut => CostedWith.op .overlay (Or3PrePlanOut.mk st2 qOut true curNode))).val
    let p2 := (CostedWith.ite s2.disc.ctrlChans.isEmpty
      (fun _ => CostedWith.op .scalarOp (Or3PrePlanOut.mk s2 qMf false 0))
      (fun _ =>
        CostedWith.bind
          (computeStateKeyCosted chan.chans s2.disc.ctrl cur.curPresent cur.curSlotVal
            s2.disc.ctrlChans s2.disc.activeSetHash)
          fun zKey =>
            CostedWith.bind (findOrAllocNodeCosted cfg s2.nodes s2.edges s2.fifo.stepIdx zKey) fun na =>
              let d1' :=
                if !s2.disc.everOverflowed && na.nodes.diagNodeEvictions != 0 then
                  { s2.disc with everOverflowed := true }
                else s2.disc
              CostedWith.bind
                (CostedWith.ite (hasPrev && f1.stepIdx != 0)
                  (fun _ =>
                    CostedWith.bind (updatePlannerCosted cfg na.nodes na.edges s2.fifo na.node rewNorm)
                      fun pl =>
                        CostedWith.ite pl.wasReset
                          (fun _ =>
                            CostedWith.bind
                              (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey)
                              fun na2 =>
                                let d2' :=
                                  if !d1'.everOverflowed && na2.nodes.diagNodeEvictions != 0 then
                                    { d1' with everOverflowed := true }
                                  else d1'
                                CostedWith.op .scalarOp
                                  (Or3State.mk d2' na2.nodes na2.edges pl.fifo, na2.node))
                          (fun _ =>
                            CostedWith.op .scalarOp
                              (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
                  (fun _ =>
                    CostedWith.op .scalarOp (Or3State.mk d1' na.nodes na.edges s2.fifo, na.node)))
                fun (st2, curNode) =>
                  CostedWith.bind
                    (overlayPlanAndExpCosted cfg st2.nodes st2.edges st2.fifo.stepIdx curNode
                      cur.curScal qMf)
                    fun qOut => CostedWith.op .overlay (Or3PrePlanOut.mk st2 qOut true curNode))).val
    p1.qVals = p2.qVals ∧ p1.planActive = p2.planActive ∧ p1.curNode = p2.curNode ∧
    p1.state.nodes = p2.state.nodes ∧ p1.state.edges = p2.state.edges ∧
    p1.state.fifo = p2.state.fifo ∧ Or3DiscCoreEq p1.state.disc p2.state.disc ∧
    p1.state.disc.everOverflowed = p2.state.disc.everOverflowed ∧
    (p1.state.nodes.diagNodeEvictions = 0 →
      (∀ zKey,
        (findOrAllocNodeCosted cfg s1.nodes s1.edges s1.fifo.stepIdx zKey).val.nodes.diagNodeEvictions = 0) →
      p1.state.disc.everOverflowed = false)
  dsimp only
  have hCCEq : (mkSt1 d1).disc.ctrlChans = (mkSt1 d2).disc.ctrlChans :=
    hSt1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCtrlEq : (mkSt1 d1).disc.ctrl = (mkSt1 d2).disc.ctrl := hSt1.1.1
  have hHashEq : (mkSt1 d1).disc.activeSetHash = (mkSt1 d2).disc.activeSetHash :=
    hSt1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [CostedWith.ite_val, CostedWith.ite_val, ← hCCEq]
  split
  · rw [CostedWith.op_val, CostedWith.op_val]
    exact ⟨rfl, rfl, rfl, hSt1.2.1, hSt1.2.2.1, hSt1.2.2.2.1, hSt1.1,
      hSt1.2.2.2.2.1.trans hSt1.2.2.2.2.2.symm, fun _ _ => hSt1.2.2.2.2.1⟩
  · rw [or3CostedBind_val, or3CostedBind_val, or3CostedBind_val, or3CostedBind_val,
        or3CostedBind_val, or3CostedBind_val, or3CostedBind_val, or3CostedBind_val,
        CostedWith.op_val, CostedWith.op_val]
    rw [← hCtrlEq, ← hHashEq, ← hSt1.2.1, ← hSt1.2.2.1, ← hSt1.2.2.2.1,
      hSt1.2.2.2.2.1, hSt1.2.2.2.2.2]
    have hCoreOvf :
        Or3DiscCoreEq
          { (mkSt1 d1).disc with everOverflowed := true }
          { (mkSt1 d2).disc with
            ctrl := (mkSt1 d1).disc.ctrl
            ctrlChans := (mkSt1 d1).disc.ctrlChans
            activeSetHash := (mkSt1 d1).disc.activeSetHash
            everOverflowed := true } :=
      ⟨rfl, hSt1.1.2.1, hSt1.1.2.2.1, hSt1.1.2.2.2.1, hSt1.1.2.2.2.2.1,
       hSt1.1.2.2.2.2.2.1, hSt1.1.2.2.2.2.2.2.1, hSt1.1.2.2.2.2.2.2.2.1,
       hSt1.1.2.2.2.2.2.2.2.2.1, hSt1.1.2.2.2.2.2.2.2.2.2.1,
       hSt1.1.2.2.2.2.2.2.2.2.2.2.1, hSt1.1.2.2.2.2.2.2.2.2.2.2.2.1,
       hSt1.1.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl, rfl⟩
    let zKey := (computeStateKeyCosted chan.chans (mkSt1 d1).disc.ctrl cur.curPresent
      cur.curSlotVal (mkSt1 d1).disc.ctrlChans (mkSt1 d1).disc.activeSetHash).val
    let na := (findOrAllocNodeCosted cfg (mkSt1 d1).nodes (mkSt1 d1).edges
      (mkSt1 d1).fifo.stepIdx zKey).val
    cases hEv1 : (na.nodes.diagNodeEvictions != 0)
    · rw [Bool.not_false, Bool.true_and, ite_false_eq_true, ite_false_eq_true]
      cases hDoPrev : (hasPrev && f1.stepIdx != 0)
      · rw [costed_ite_false, costed_ite_false, CostedWith.op_val, CostedWith.op_val]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSt1.1,
          hSt1.2.2.2.2.1.trans hSt1.2.2.2.2.2.symm, fun _ _ => hSt1.2.2.2.2.1⟩
      · rw [costed_ite_true, costed_ite_true, or3CostedBind_val, or3CostedBind_val]
        let pl := (updatePlannerCosted cfg na.nodes na.edges (mkSt1 d1).fifo na.node rewNorm).val
        cases hRst : pl.wasReset
        · rw [costed_ite_false, costed_ite_false, CostedWith.op_val, CostedWith.op_val]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSt1.1,
            hSt1.2.2.2.2.1.trans hSt1.2.2.2.2.2.symm, fun _ _ => hSt1.2.2.2.2.1⟩
        · rw [costed_ite_true, costed_ite_true, or3CostedBind_val, or3CostedBind_val,
            CostedWith.op_val, CostedWith.op_val, hSt1.2.2.2.2.1, hSt1.2.2.2.2.2]
          let na2 := (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey).val
          cases hEv2 : (na2.nodes.diagNodeEvictions != 0)
          · rw [Bool.not_false, Bool.true_and, ite_false_eq_true, ite_false_eq_true]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSt1.1,
              hSt1.2.2.2.2.1.trans hSt1.2.2.2.2.2.symm, fun _ _ => hSt1.2.2.2.2.1⟩
          · rw [Bool.not_false, Bool.true_and, ite_true_eq_true, ite_true_eq_true]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, fun hFinEv _ => ?_⟩
            · exact hSt1.1
            · have hFalse : (na2.nodes.diagNodeEvictions != 0) = false := by
                rw [hFinEv]; rfl
              rw [hFalse] at hEv2
              cases hEv2
    · rw [Bool.not_false, Bool.true_and, ite_true_eq_true, ite_true_eq_true]
      cases hDoPrev : (hasPrev && f1.stepIdx != 0)
      · rw [costed_ite_false, costed_ite_false, CostedWith.op_val, CostedWith.op_val]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCoreOvf, rfl, fun _ hNoEv => ?_⟩
        have hFalse : (na.nodes.diagNodeEvictions != 0) = false := by
          rw [hNoEv zKey]; rfl
        rw [hFalse] at hEv1
        cases hEv1
      · rw [costed_ite_true, costed_ite_true, or3CostedBind_val, or3CostedBind_val]
        let pl := (updatePlannerCosted cfg na.nodes na.edges (mkSt1 d1).fifo na.node rewNorm).val
        cases hRst : pl.wasReset
        · rw [costed_ite_false, costed_ite_false, CostedWith.op_val, CostedWith.op_val]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCoreOvf, rfl, fun _ hNoEv => ?_⟩
          have hFalse : (na.nodes.diagNodeEvictions != 0) = false := by
            rw [hNoEv zKey]; rfl
          rw [hFalse] at hEv1
          cases hEv1
        · rw [costed_ite_true, costed_ite_true, or3CostedBind_val, or3CostedBind_val,
            CostedWith.op_val, CostedWith.op_val]
          rw [Bool.not_true, Bool.false_and, ite_false_eq_true, ite_false_eq_true]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCoreOvf, rfl, fun _ hNoEv => ?_⟩
          have hFalse : (na.nodes.diagNodeEvictions != 0) = false := by
            rw [hNoEv zKey]; rfl
          rw [hFalse] at hEv1
          cases hEv1

end Acorn.Or3
