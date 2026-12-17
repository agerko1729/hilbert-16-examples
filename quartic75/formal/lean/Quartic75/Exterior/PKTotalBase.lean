import Quartic75.Late.LLTotalBase
import Quartic75.Exterior.PKTurn

/-! # Integer sign test for the exterior peak integrals

Both branches use the common denominator m Q(left) Q(right).
The full contour reverses the sign of the three arc integrals.
The cut contour includes the wall and its right minus left boundary term.
-/
namespace PKChord.Cert
open Quartic75 MidChord.Poly MidChord.Poly.Model
open MidChord.Check (qv qv_fit)
open LateChord.Cert (WallData denM denR den_fit den_upper bnum bnum_fit signed_lower)
set_option autoImplicit false

def netM (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z : ℤ) :=
  let arcs := literal x + literal y + literal z
  if full then denM wd * (-arcs) else
    let left := literal wd.a
    let right := literal wd.b
    let wallInt := half * (literal wd.integral * literal 1)
    denM wd * (arcs + tauM b0 * wallInt) +
      literal jr * qv left * bnum right - literal jl * qv right * bnum left

def score (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z i : ℤ) (mag : ℕ) : ℤ :=
  let f := netM full b0 wd jr jl x y z
  2*(i*atZ f.p 0 - f.err)*10^mag - 3*(denM wd).atSize 0

noncomputable section
def estimate (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z : ℤ) :=
  let arcs := val x + val y + val z
  if full then -arcs else arcs +
    (tau (ell b0) * ((wd.integral:ℝ)/(2*(S:ℝ)^2)) +
      val jr * LateChord.B (val wd.b) - val jl * LateChord.B (val wd.a))

private theorem zero_ok : |(0:ℝ)| ≤ 1 := by norm_num

private theorem wallInt_fit (wd : WallData) :
    Fits 0 (half * (literal wd.integral * literal 1)) ((wd.integral:ℝ)/(2*(S:ℝ)^2)) := by
  rw [show (wd.integral:ℝ)/(2*(S:ℝ)^2) = (1/2:ℝ)*(val wd.integral * val 1) by
    simp only [val, Int.cast_one]; ring]
  exact half_fits.mul ((literal_fits wd.integral).mul (literal_fits 1) zero_ok) zero_ok

variable {full : Bool} {b0 jr jl x y z i : ℤ} {wd : WallData} {mag : ℕ}

theorem net_fit (ht : 0 < tauR b0) (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b)) :
    Fits 0 (netM full b0 wd jr jl x y z) (denR wd * estimate full b0 wd jr jl x y z) := by
  have hs := ((literal_fits (t:=0) x).add (literal_fits y)).add (literal_fits z)
  cases full
  · have ha' := literal_fits (t:=0) wd.a
    have hb' := literal_fits (t:=0) wd.b
    have hw := (tauM_fit ht zero_ok).mul (wallInt_fit wd) zero_ok
    have hp := (den_fit wd).mul (hs.add hw) zero_ok
    have hr := ((literal_fits jr).mul (qv_fit zero_ok ha') zero_ok).mul
      (bnum_fit zero_ok hb' hb.ne') zero_ok
    have hl := ((literal_fits jl).mul (qv_fit zero_ok hb') zero_ok).mul
      (bnum_fit zero_ok ha' ha.ne') zero_ok
    simp only [netM, estimate, Bool.false_eq_true, if_false]
    convert (hp.add hr).sub hl using 1
    unfold denR
    ring
  · exact (den_fit wd).mul hs.neg zero_ok

theorem signed_estimate (ht : 0 < tauR b0) (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b))
    (hi : |i| = 1) (hs : 0 < score full b0 wd jr jl x y z i mag) :
    (3/2)/10^mag < (i:ℝ)*estimate full b0 wd jr jl x y z := by
  let f := netM full b0 wd jr jl x y z
  let E := estimate full b0 wd jr jl x y z
  have hd : 0 < denR wd := mul_pos (mul_pos Chart.m_pos ha) hb
  have hh : 0 < (10:ℝ)^mag := by positivity
  have hl : ((i*atZ f.p 0 - f.err : ℤ):ℝ) ≤ (S:ℝ)*((i:ℝ)*(denR wd * E)) :=
    signed_lower (net_fit ht ha hb) hi
  have hn : 3*(denM wd).atSize 0 < 2*(i*atZ f.p 0 - f.err)*10^mag := sub_pos.mp hs
  have he : (3:ℝ)*(denM wd).atSize 0 < 2*((i*atZ f.p 0 - f.err:ℤ):ℝ)*10^mag := by
    exact_mod_cast hn
  apply (div_lt_iff₀ hh).mpr
  apply lt_of_mul_lt_mul_left _ (mul_nonneg Sp.le hd.le)
  change (S:ℝ)*denR wd * (3/2) < (S:ℝ)*denR wd * ((i:ℝ)*E * 10^mag)
  linarith only [he, den_upper wd, mul_le_mul_of_nonneg_right hl hh.le]

#print axioms signed_estimate
end
end PKChord.Cert
