import Quartic75.Full.FOLiteralCorrection
import Quartic75.Full.FOPackedBase
import Quartic75.Full.FOFieldData

/-! # All thirty packed coefficients enclose the specified real constants -/
namespace Full75.Packed
open Model (Fits)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem field_fits (s : ℝ) : CoeffFits s field CertReal.coeff where
  m := Fits.literal (Literal.m_range.round (v:=FieldCode.m) (by decide +kernel))
  nu := Fits.literal (Literal.nu_range.round (v:=FieldCode.nu) (by decide +kernel))
  scale := Fits.literal (Literal.scale_range.round (v:=FieldCode.scale) (by decide +kernel))
  p := Fits.literal (Literal.p_range.round (v:=FieldCode.p) (by decide +kernel))
  q := Fits.literal (Literal.q_range.round (v:=FieldCode.q) (by decide +kernel))
  c := Fits.literal (Literal.c_range.round (v:=FieldCode.c) (by decide +kernel))
  e := Fits.literal (Literal.e_range.round (v:=FieldCode.e) (by decide +kernel))
  d := Fits.literal (Literal.d_range.round (v:=FieldCode.d) (by decide +kernel))
  U0 := Fits.literal (Literal.U0_range.round (v:=FieldCode.U0) (by decide +kernel))
  W0 := Fits.literal (Literal.W0_range.round (v:=FieldCode.W0) (by decide +kernel))
  gamma := Fits.literal (Literal.gamma_range.round (v:=FieldCode.gamma) (by decide +kernel))
  g := Fits.literal (Literal.g_range.round (v:=FieldCode.g) (by decide +kernel))
  a0 := Fits.literal (Literal.a0_range.round (v:=FieldCode.a0) (by decide +kernel))
  a1 := Fits.literal (Literal.a1_range.round (v:=FieldCode.a1) (by decide +kernel))
  a2 := Fits.literal (Literal.a2_range.round (v:=FieldCode.a2) (by decide +kernel))
  a3 := Fits.literal (Literal.a3_range.round (v:=FieldCode.a3) (by decide +kernel))
  a4 := Fits.literal (Literal.a4_range.round (v:=FieldCode.a4) (by decide +kernel))
  a5 := Fits.literal (Literal.a5_range.round (v:=FieldCode.a5) (by decide +kernel))
  t0 := Fits.literal (Literal.t0_range.round (v:=FieldCode.t0) (by decide +kernel))
  t1 := Fits.literal (Literal.t1_range.round (v:=FieldCode.t1) (by decide +kernel))
  t3 := Fits.literal (Literal.t3_range.round (v:=FieldCode.t3) (by decide +kernel))
  t5 := Fits.literal (Literal.t5_range.round (v:=FieldCode.t5) (by decide +kernel))
  uU := Fits.literal (Literal.uU_range.round (v:=FieldCode.uU) (by decide +kernel))
  uW := Fits.literal (Literal.uW_range.round (v:=FieldCode.uW) (by decide +kernel))
  r0 := Fits.literal (Literal.r0_range.round (v:=FieldCode.r0) (by decide +kernel))
  r1 := Fits.literal (Literal.r1_range.round (v:=FieldCode.r1) (by decide +kernel))
  r2 := Fits.literal (Literal.r2_range.round (v:=FieldCode.r2) (by decide +kernel))
  s0 := Fits.literal (Literal.s0_range.round (v:=FieldCode.s0) (by decide +kernel))
  s1 := Fits.literal (Literal.s1_range.round (v:=FieldCode.s1) (by decide +kernel))
  s2 := Fits.literal (Literal.s2_range.round (v:=FieldCode.s2) (by decide +kernel))

end Full75.Packed
