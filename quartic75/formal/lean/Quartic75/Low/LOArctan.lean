import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Short polynomial estimates for the arctangent -/
namespace LowChord.Mid.Prim
noncomputable section
set_option autoImplicit false
open Real
variable {x : ℝ}

def poly (u : ℝ) := u - u^3/3 + u^5/5 - u^7/7 + u^9/9 - u^11/11

private lemma res (u : ℝ) :
    HasDerivAt (fun t => arctan t - poly t) (u^12/(1+u^2)) u := by
  have hi := hasDerivAt_id' u
  have h1 := (hi.sub ((hi.pow 3).div_const 3)).add ((hi.pow 5).div_const 5)
  have h2 := (h1.sub ((hi.pow 7).div_const 7)).add ((hi.pow 9).div_const 9)
  have h3 := h2.sub ((hi.pow 11).div_const 11)
  apply ((hasDerivAt_arctan u).sub h3).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,mul_one]
  field_simp
  ring

private lemma other (u : ℝ) :
    HasDerivAt (fun t => t^13/13 - (arctan t - poly t)) (u^14/(1+u^2)) u := by
  apply ((((hasDerivAt_id' u).pow 13).div_const 13).sub (res u)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,mul_one]
  field_simp
  ring

private lemma short (hx : 0 ≤ x) (hu : x ≤ 1/3) : |arctan x - poly x| ≤ 1/10^7 := by
  have ha := monotone_of_deriv_nonneg (fun u => (res u).differentiableAt)
    (fun u => by rw [(res u).deriv]; positivity)
  have hb := monotone_of_deriv_nonneg (fun u => (other u).differentiableAt)
    (fun u => by rw [(other u).deriv]; positivity)
  have hm := ha hx
  have hn := hb hx
  have h0 : poly 0 = 0 := by norm_num [poly]
  simp only [h0,arctan_zero,sub_zero,zero_pow (by decide : 13 ≠ 0),zero_div] at hm hn
  have hp := pow_le_pow_left₀ hx hu 13
  rw [abs_of_nonneg hm]
  linarith only [hn,hp]

theorem small (hx : |x| ≤ 1/3) : |arctan x - poly x| ≤ 1/10^7 := by
  rcases le_total 0 x with hl|hl
  · exact short hl ((le_abs_self _).trans hx)
  · have hh := short (neg_nonneg.mpr hl) ((neg_le_abs _).trans hx)
    rw [arctan_neg,show poly (-x) = -poly x by unfold poly; ring,
      neg_sub_neg,abs_sub_comm] at hh
    exact hh

def appr (t : ℝ) := if t ≤ 2 then (31415926/10^7)/4 + poly ((t-1)/(1+t))
  else (31415926/10^7)/2 - poly t⁻¹

theorem approx (hx : 1/2 ≤ x) (hk : x ≤ 2 ∨ 3 ≤ x) :
    |arctan x - appr x| ≤ 1/10^6 := by
  have hp : 0 < x := by linarith only [hx]
  rcases hk with hl | hl
  · have hu : 0 < 1+x := by positivity
    have hb : |(x-1)/(1+x)| ≤ 1/3 := abs_le.mpr ⟨
      (le_div_iff₀ hu).mpr (by linarith only [hx]),(div_le_iff₀ hu).mpr (by linarith only [hl])⟩
    have ht := arctan_add (show x*(-1) < 1 by linarith only [hp])
    rw [arctan_neg,arctan_one,← sub_eq_add_neg,← sub_eq_add_neg,mul_neg_one,sub_neg_eq_add] at ht
    rw [appr,if_pos hl]
    have h := abs_le.mp (small hb)
    exact abs_le.mpr ⟨by linarith only [ht,pi_gt_d6,h.1], by linarith only [ht,pi_lt_d6,h.2]⟩
  · have hb : |x⁻¹| ≤ 1/3 := by
      rw [abs_of_pos (inv_pos.mpr hp),← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hl
    have h := abs_le.mp (small hb)
    have ht := arctan_inv_of_pos hp
    rw [appr,if_neg (by linarith only [hl])]
    exact abs_le.mpr ⟨by linarith only [ht,pi_gt_d6,h.2], by linarith only [ht,pi_lt_d6,h.1]⟩

end
end LowChord.Mid.Prim
