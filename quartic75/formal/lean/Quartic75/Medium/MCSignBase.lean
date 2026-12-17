import Quartic75.Medium.MCVerifyBase
import Quartic75.Medium.MCDensity
import Quartic75.Medium.MCBrackets

/-! # Endpoint signs for the genuine contour using integer tests -/
namespace MidChord.Check
open Poly Poly.Model
set_option autoImplicit false
set_option exponentiation.threshold 300
noncomputable section

variable {s : Sample} {j : ℤ}

/-- The integer on the left encodes twice the rational integral,
    in units of S to the power minus two. -/
theorem Valid.signed (hv : Valid s) (hl : val s.l ∈ left) (hb : val s.b ∈ right)
    (hj : |(j:ℝ)| = 1) (hg : 4*S^2 < j*s.integral*10^192) :
    1/10^192 < (j:ℝ)*I (val s.b) := by
  have h := (hv.approx hl hb).bound
  rw [s.int_eq] at h
  have hm : |(j:ℝ)*I (val s.b) - j*((s.integral:ℝ)/(2*(S:ℝ)^2))| ≤ 1/10^200 := by
    rw [← mul_sub,abs_mul,hj,one_mul]
    exact h
  have ho : 4*(S:ℝ)^2 < (j:ℝ)*s.integral*10^192 := by exact_mod_cast hg
  have ht : 2/10^192 < (j:ℝ)*((s.integral:ℝ)/(2*(S:ℝ)^2)) := by
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (mul_pos (by norm_num) (sq_pos_of_pos Sp))]
    linarith only [ho]
  linarith only [ht,(abs_le.mp hm).1]

end
end MidChord.Check
