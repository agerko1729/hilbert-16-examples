import Quartic77.Full.FORefined
import Quartic77.Full.FOPackedBase
import Quartic77.Full.FOFieldData

/-! Kernel checks of all 30 rounded rational constants. -/
namespace Full77.Packed
open Quartic77.Fixed
open Model (Fits)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem rat_fit (s : ℝ) {v : ℤ} {y : ℚ}
    (h : |(S:ℚ)*y-v| ≤ 1) : Fits s (Model.literal v 1) (y:ℝ) := by
  apply Fits.literal
  exact_mod_cast h

private theorem wall_ok : |(S:ℚ)*Data.t0-FieldCode.t0| ≤ 1 := by
  have he : |(S:ℚ)*Quartic77.Concrete.approxWall-FieldCode.t0| ≤ 1/2 := by decide +kernel
  have hp : (S:ℚ) * Quartic77.Concrete.wallError ≤ 1/2 := by decide +kernel
  have pos : 0 ≤ (S:ℚ) := by exact_mod_cast Model.Sp.le
  have near : |Data.t0-Quartic77.Concrete.approxWall| ≤ Quartic77.Concrete.wallError :=
    Quartic77.Concrete.t0_refined
  have ha := (mul_le_mul_of_nonneg_left near pos).trans hp
  rw [←abs_of_nonneg pos,←abs_mul,mul_sub] at ha
  exact (abs_sub_le _ ((S:ℚ)*Quartic77.Concrete.approxWall) _).trans (by linarith only [ha,he])

private theorem m_ok : |(S:ℚ)*Data.m-FieldCode.m| ≤ 1 := by decide +kernel
private theorem p_ok : |(S:ℚ)*Data.p-FieldCode.p| ≤ 1 := by decide +kernel
private theorem q_ok : |(S:ℚ)*Data.q-FieldCode.q| ≤ 1 := by decide +kernel
private theorem c_ok : |(S:ℚ)*Data.c-FieldCode.c| ≤ 1 := by decide +kernel
private theorem e_ok : |(S:ℚ)*Data.e-FieldCode.e| ≤ 1 := by decide +kernel
private theorem d_ok : |(S:ℚ)*Data.d-FieldCode.d| ≤ 1 := by decide +kernel
private theorem gamma_ok : |(S:ℚ)*Data.gamma-FieldCode.gamma| ≤ 1 := by decide +kernel
private theorem g_ok : |(S:ℚ)*Data.g-FieldCode.g| ≤ 1 := by decide +kernel
private theorem a0_ok : |(S:ℚ)*Data.a0-FieldCode.a0| ≤ 1 := by decide +kernel
private theorem a1_ok : |(S:ℚ)*Data.a1-FieldCode.a1| ≤ 1 := by decide +kernel
private theorem a2_ok : |(S:ℚ)*Data.a2-FieldCode.a2| ≤ 1 := by decide +kernel
private theorem a3_ok : |(S:ℚ)*Data.a3-FieldCode.a3| ≤ 1 := by decide +kernel
private theorem a4_ok : |(S:ℚ)*Data.a4-FieldCode.a4| ≤ 1 := by decide +kernel
private theorem a5_ok : |(S:ℚ)*Data.a5-FieldCode.a5| ≤ 1 := by decide +kernel
private theorem t1_ok : |(S:ℚ)*Data.t1-FieldCode.t1| ≤ 1 := by decide +kernel
private theorem t3_ok : |(S:ℚ)*Data.t3-FieldCode.t3| ≤ 1 := by decide +kernel
private theorem t5_ok : |(S:ℚ)*Data.t5-FieldCode.t5| ≤ 1 := by decide +kernel
private theorem uU_ok : |(S:ℚ)*Data.uU-FieldCode.uU| ≤ 1 := by decide +kernel
private theorem uW_ok : |(S:ℚ)*Data.uW-FieldCode.uW| ≤ 1 := by decide +kernel
private theorem r0_ok : |(S:ℚ)*Data.r0-FieldCode.r0| ≤ 1 := by decide +kernel
private theorem r1_ok : |(S:ℚ)*Data.r1-FieldCode.r1| ≤ 1 := by decide +kernel
private theorem r2_ok : |(S:ℚ)*Data.r2-FieldCode.r2| ≤ 1 := by decide +kernel
private theorem s0_ok : |(S:ℚ)*Data.s0-FieldCode.s0| ≤ 1 := by decide +kernel
private theorem s1_ok : |(S:ℚ)*Data.s1-FieldCode.s1| ≤ 1 := by decide +kernel
private theorem s2_ok : |(S:ℚ)*Data.s2-FieldCode.s2| ≤ 1 := by decide +kernel

theorem field_fits (s : ℝ) : CoeffFits s field CertReal.coeff where
  nu := by
    have h := rat_fit s (v:=FieldCode.nu) (y:=Data.nu) (by decide +kernel)
    change Fits s (Model.literal FieldCode.nu 1) (Chart.m⁻¹)
    simpa only [Data.nu,one_div,Rat.cast_inv,Chart.m] using h
  scale := by
    have h := rat_fit s (v:=FieldCode.scale) (y:=1/10^32) (by decide +kernel)
    change Fits s (Model.literal FieldCode.scale 1) (4*a^2)
    have he : (((1/10^32:ℚ)):ℝ) = 4*a^2 := by norm_num [a]
    rwa [he] at h
  t0 := rat_fit s wall_ok
  U0 := by
    have h := rat_fit s (v:=FieldCode.U0) (y:=Quartic77.Concrete.U Quartic77.Input.xi)
      (by decide +kernel)
    rw [Quartic77.Fixed.Dyadic.Contact.wallU] at h
    exact h
  W0 := by
    have h := rat_fit s (v:=FieldCode.W0) (y:=Quartic77.Concrete.W Quartic77.Input.xi)
      (by decide +kernel)
    rw [Quartic77.Fixed.Dyadic.Contact.wallW] at h
    exact h
  m := rat_fit s m_ok
  p := rat_fit s p_ok
  q := rat_fit s q_ok
  c := rat_fit s c_ok
  e := rat_fit s e_ok
  d := rat_fit s d_ok
  gamma := rat_fit s gamma_ok
  g := rat_fit s g_ok
  a0 := rat_fit s a0_ok
  a1 := rat_fit s a1_ok
  a2 := rat_fit s a2_ok
  a3 := rat_fit s a3_ok
  a4 := rat_fit s a4_ok
  a5 := rat_fit s a5_ok
  t1 := rat_fit s t1_ok
  t3 := rat_fit s t3_ok
  t5 := rat_fit s t5_ok
  uU := rat_fit s uU_ok
  uW := rat_fit s uW_ok
  r0 := rat_fit s r0_ok
  r1 := rat_fit s r1_ok
  r2 := rat_fit s r2_ok
  s0 := rat_fit s s0_ok
  s1 := rat_fit s s1_ok
  s2 := rat_fit s s2_ok

end Full77.Packed
