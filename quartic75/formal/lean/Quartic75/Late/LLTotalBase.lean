import Quartic75.Late.LLWallModel
import Quartic75.Late.LLTurn

/-!
# Enclosure of the sum after clearing the two endpoint denominators

The integer wall integral has scale 2S². Both arc integrals and
the two endpoint markers have scale S. The common positive
denominator for the endpoint corrections is m Q(a) Q(b).
-/
namespace LateChord.Cert
open Quartic75 MidChord.Poly MidChord.Poly.Model
open MidChord.Check (qv qv_fit)
open MidChord.Input (m_fits)
set_option autoImplicit false

def denM (wd : WallData) := MidChord.Input.m * qv (literal wd.a) * qv (literal wd.b)

def netM (r0 : ℤ) (wd : WallData) (ja jb symTot singleTot : ℤ) :=
  let a := literal wd.a
  let b := literal wd.b
  let wallInt := half * (literal wd.integral * literal 1)
  denM wd * (literal symTot + literal singleTot + tauM r0 * wallInt) +
    literal ja * qv b * bnum a - literal jb * qv a * bnum b

/-- A positive integer score certifies twice the desired margin
before accounting for the analytic error. -/
def score (r0 : ℤ) (wd : WallData) (ja jb symTot singleTot i : ℤ) (mag : ℕ) : ℤ :=
  let f := netM r0 wd ja jb symTot singleTot
  (i*atZ f.p 0 - f.err)*10^mag - 2*(denM wd).atSize 0

noncomputable section

def denR (wd : WallData) := Chart.m * Q (val wd.a) * Q (val wd.b)

def estimate (r0 : ℤ) (wd : WallData) (ja jb symTot singleTot : ℤ) :=
  val symTot + val singleTot + tau (ell r0) * ((wd.integral:ℝ)/(2*(S:ℝ)^2)) +
    val ja * B (val wd.a) - val jb * B (val wd.b)

private theorem zero_ok : |(0:ℝ)| ≤ 1 := by norm_num

theorem den_fit (wd : WallData) : Fits 0 (denM wd) (denR wd) :=
  (m_fits.mul (qv_fit zero_ok (literal_fits wd.a)) zero_ok).mul
    (qv_fit zero_ok (literal_fits wd.b)) zero_ok

private theorem wallInt_fit (wd : WallData) :
    Fits 0 (half * (literal wd.integral * literal 1)) ((wd.integral:ℝ)/(2*(S:ℝ)^2)) := by
  have he := half_fits.mul ((literal_fits wd.integral).mul (literal_fits 1) zero_ok) zero_ok
  rw [show (wd.integral:ℝ)/(2*(S:ℝ)^2) = (1/2:ℝ)*(val wd.integral * val 1) by
    simp only [val,Int.cast_one]; ring]
  exact he

theorem net_fit {r0 : ℤ} (ht : 0 < tauR r0) (wd : WallData) (ja jb symTot singleTot : ℤ)
    (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b)) :
    Fits 0 (netM r0 wd ja jb symTot singleTot) (denR wd * estimate r0 wd ja jb symTot singleTot) := by
  have ha' := literal_fits (t:=0) wd.a
  have hb' := literal_fits (t:=0) wd.b
  have hw := (tauM_fit ht zero_ok).mul (wallInt_fit wd) zero_ok
  have hp := (den_fit wd).mul (((literal_fits symTot).add (literal_fits singleTot)).add hw) zero_ok
  have hl := ((literal_fits ja).mul (qv_fit zero_ok hb') zero_ok).mul
    (bnum_fit zero_ok ha' ha.ne') zero_ok
  have hr := ((literal_fits jb).mul (qv_fit zero_ok ha') zero_ok).mul
    (bnum_fit zero_ok hb' hb.ne') zero_ok
  unfold netM
  convert (hp.add hl).sub hr using 1
  unfold estimate denR
  ring

/-- The lower endpoint for the signed value must subtract the
model error for both orientations. -/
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

theorem signed_estimate {r0 ja jb symTot singleTot i : ℤ} {wd : WallData} {mag : ℕ}
    (ht : 0 < tauR r0) (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b))
    (hi : |i| = 1) (hs : 0 < score r0 wd ja jb symTot singleTot i mag) :
    2/10^mag < (i:ℝ)*estimate r0 wd ja jb symTot singleTot := by
  let f := netM r0 wd ja jb symTot singleTot
  let E := estimate r0 wd ja jb symTot singleTot
  have hd : 0 < denR wd := mul_pos (mul_pos Chart.m_pos ha) hb
  have hh : 0 < (10:ℝ)^mag := by positivity
  have hl : ((i*atZ f.p 0 - f.err : ℤ):ℝ) ≤ (S:ℝ)*((i:ℝ)*(denR wd * E)) :=
    signed_lower (net_fit ht wd ja jb symTot singleTot ha hb) hi
  have hn : 2*(denM wd).atSize 0 < (i*atZ f.p 0 - f.err)*10^mag := sub_pos.mp hs
  have he : (2:ℝ)*(denM wd).atSize 0 < ((i*atZ f.p 0 - f.err:ℤ):ℝ)*10^mag := by
    exact_mod_cast hn
  apply (div_lt_iff₀ hh).mpr
  apply lt_of_mul_lt_mul_left _ (mul_nonneg Sp.le hd.le)
  change (S:ℝ)*denR wd * 2 < (S:ℝ)*denR wd * ((i:ℝ)*E * 10^mag)
  linarith only [he, den_upper wd, mul_le_mul_of_nonneg_right hl hh.le]

#print axioms net_fit
#print axioms signed_estimate

end
end LateChord.Cert
