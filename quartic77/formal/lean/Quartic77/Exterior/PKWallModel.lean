import Quartic77.Exterior.PKWall
import Quartic77.Early.Arithmetic

/-! # Polynomial residual on the wall -/
namespace Late77
export Mid77 (X)
export Wide77 (d)
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false

def wr (z c w : ℝ) :=
  w*(Chart.m*Q z^2*K z) - num z + c*Chart.m*(K' z*Q z^2+Chart.m*Q' z*Q z*K z)

structure WallPanel (tol a b c : ℝ) (pw : ℝ → ℝ) : Prop where
  magnitude : |c| ≤ 10
  cont : Continuous pw
  res : ∀ t ∈ Icc (-1:ℝ) 1, |wr (X a b t) c (pw t)| ≤ tol

end
end Late77




/-! # Integer certificate for the weighted wall integral -/
namespace Late77.Cert
open Quartic77.Fixed Mid77.Input MidChord.Poly MidChord.Poly.Model
open Mid77.Check (one two one_fit two_fit sq sq_fit qv kv wallU wallW ha hb A1 A2 evE evT
  qv_fit kv_fit wallU_fit wallW_fit ha_fit hb_fit E_fit T_fit)
set_option autoImplicit false

def bnum (v : Model) := m*evE v-evT v
def dq (v : Model) := -two*v
def dk (v : Model) := two*(hb-ha*v)
def dt (v : Model) := t1+unit 3*t3*sq v+unit 5*t5*sq (sq v)
def om (v : Model) := A1 (qv v)*e - A2 (qv v)*c -
  half*qv v*(a2*wallW v - a5*wallU v)*dq v - g*dk v
def numer (v : Model) :=
  (m*om v-dt v)*qv v-(m-one)*evT v*dq v-sq m*g*dq v*kv v

structure WallData where
  a : ℤ
  b : ℤ
  c : ℤ
  pw : P

namespace WallData
def integral (wd : WallData) := (wd.b-wd.a)*Wide77.Check.integral wd.pw
def res (wd : WallData) :=
  let v := Wide77.Check.affine (.dy wd.a) (.dy wd.b)
  let z := qv v
  let y := kv v
  exactP (diff wd.pw)*(m*sq z*y)-numer v+
    literal wd.c*m*(dk v*sq z+m*dq v*z*y)

structure Valid (wd : WallData) (digits : ℕ) : Prop where
  magnitude : |wd.c| ≤ 10*S
  res : wd.res.absSize * 10^digits ≤ S

end WallData
noncomputable section
variable {t u : ℝ} {v : Model} (ht : |t| ≤ 1) (hf : Fits t v u)
include ht hf

theorem bnum_fit (hx : Q u ≠ 0) : Fits t (bnum v) (Chart.m*Q u*B u) := by
  rw [B,mul_div_cancel₀ _ (mul_ne_zero Chart.m_pos.ne' hx)]
  exact (m_fits.mul (E_fit ht hf) ht).sub (T_fit ht hf)

private theorem dq_fit : Fits t (dq v) (Q' u) := two_fit.neg.mul hf ht
private theorem dk_fit : Fits t (dk v) (K' u) :=
  two_fit.mul ((hb_fit ht).sub ((ha_fit ht).mul hf ht)) ht

private theorem dt_fit : Fits t (dt v) (T' u) := by
  have h3 : Fits t (unit 3) 3 := by simpa only [Int.cast_ofNat] using unit_fits (t:=t) 3
  have h5 : Fits t (unit 5) 5 := by simpa only [Int.cast_ofNat] using unit_fits (t:=t) 5
  have h2 := sq_fit hf ht
  rw [T',show u^4=(u^2)^2 by ring]
  exact (t1_fits.add ((h3.mul t3_fits ht).mul h2 ht)).add
    ((h5.mul t5_fits ht).mul (sq_fit h2 ht) ht)

private theorem om_fit : Fits t (om v) (omega u) := by
  rw [omega_eq]
  have hz := qv_fit ht hf
  have hz2 := sq_fit hz ht
  have h1 := (a0_fits.add (a1_fits.mul hz ht)).add (a2_fits.mul hz2 ht)
  have h2 := (a3_fits.add (a4_fits.mul hz ht)).add (a5_fits.mul hz2 ht)
  have hA := (h1.mul e_fits ht).sub (h2.mul c_fits ht)
  have hB := (a2_fits.mul (wallW_fit ht hf) ht).sub (a5_fits.mul (wallU_fit ht hf) ht)
  exact (hA.sub (((half_fits.mul hz ht).mul hB ht).mul (dq_fit ht hf) ht)).sub
    (g_fits.mul (dk_fit ht hf) ht)

private theorem numer_fit : Fits t (numer v) (num u) := by
  have hu := dq_fit ht hf
  have hA := ((m_fits.mul (om_fit ht hf) ht).sub (dt_fit ht hf)).mul (qv_fit ht hf) ht
  have hB := ((m_fits.sub one_fit).mul (T_fit ht hf) ht).mul hu ht
  have hC := (((sq_fit m_fits ht).mul g_fits ht).mul hu ht).mul (kv_fit ht hf) ht
  exact (hA.sub hB).sub hC

omit hf
theorem WallData.res_fit (wd : WallData) :
    Fits t wd.res (wr (X (val wd.a) (val wd.b) t) (val wd.c) (eval (diff wd.pw) t)) := by
  have h := Wide77.Check.affine_fits (.dy wd.a) (.dy wd.b) ht
  have z := qv_fit ht h
  have y := kv_fit ht h
  have z2 := sq_fit z ht
  have hA := (exact_fits (diff wd.pw)).mul ((m_fits.mul z2 ht).mul y ht) ht
  have hC := ((dk_fit ht h).mul z2 ht).add (((m_fits.mul (dq_fit ht h) ht).mul z ht).mul y ht)
  exact (hA.sub (numer_fit ht h)).add (((literal_fits wd.c).mul m_fits ht).mul hC ht)

omit ht

theorem WallData.panel (wd : WallData) {digits : ℕ} (hv : wd.Valid digits) :
    WallPanel (1/10^digits) (val wd.a) (val wd.b) (val wd.c) (eval (diff wd.pw)) := by
  refine ⟨?_,Model.continuous _,?_⟩
  · rw [val,abs_div,abs_of_pos Sp,div_le_iff₀ Sp]
    exact_mod_cast hv.magnitude
  · intro t ht
    have h := (wd.res_fit (abs_le.mpr ht)).size (abs_le.mpr ht)
    have he : (wd.res.absSize:ℝ) * 10^digits ≤ S := by exact_mod_cast hv.res
    have hz : (wd.res.absSize:ℝ) ≤ (S:ℝ)*(1/10^digits) := by
      rw [mul_one_div]
      exact (le_div_iff₀ (by positivity)).mpr he
    exact le_of_mul_le_mul_left (h.trans hz) Sp

theorem WallData.int_eq (wd : WallData) :
    Late77.d (val wd.a) (val wd.b) * (∫ t in (-1:ℝ)..1, eval (diff wd.pw) t) =
      (wd.integral:ℝ)/(2*(S:ℝ)^2) :=
  by
    rw [Wide77.Check.int_eq,integral,Int.cast_mul,Int.cast_sub]
    unfold Wide77.d val
    ring


end
end Late77.Cert




/-!
# Enclosure of the sum after clearing the two endpoint denominators

The integer wall integral has scale 2S². Both arc integrals and
the two endpoint markers have scale S. The common positive
denominator for the endpoint corrections is m Q(a) Q(b).
-/
namespace Late77.Cert
open Quartic77.Fixed MidChord.Poly MidChord.Poly.Model
open Mid77.Check (qv qv_fit)
open Mid77.Input (m_fits)
set_option autoImplicit false

def denM (wd : WallData) := Mid77.Input.m * qv (literal wd.a) * qv (literal wd.b)

noncomputable section

def denR (wd : WallData) := Chart.m * Q (val wd.a) * Q (val wd.b)

private theorem zero_ok : |(0:ℝ)| ≤ 1 := by norm_num

theorem den_fit (wd : WallData) : Fits 0 (denM wd) (denR wd) :=
  (m_fits.mul (qv_fit zero_ok (literal_fits wd.a)) zero_ok).mul
    (qv_fit zero_ok (literal_fits wd.b)) zero_ok

theorem signed_lower {v : ℝ} {f : Model} {i : ℤ} (hv : Fits 0 f v) (hi : |i| = 1) :
    ((i * atZ f.p 0 - f.err : ℤ):ℝ) ≤ (S:ℝ)*((i:ℝ)*v) := by
  have hs : |(i:ℝ)| = 1 := by exact_mod_cast hi
  have he := atZ_ev f.p 0
  rw [Int.cast_zero] at he
  have hl : |(i:ℝ) * ((S:ℝ)*v - (atZ f.p 0:ℝ))| ≤ f.err := by
    rw [abs_mul, hs, one_mul, ← he]
    exact hv
  rw [Int.cast_sub, Int.cast_mul]
  linarith only [(abs_le.mp hl).1]

theorem den_upper (wd : WallData) : (S:ℝ)*denR wd ≤ (denM wd).atSize 0 := by
  have hd : Fits (↑(0:ℤ)) (denM wd) (denR wd) := by simpa only [Int.cast_zero] using den_fit wd
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) Sp.le).trans hd.sizeAt

end
end Late77.Cert
