import Quartic75.Late.LLAnchorRoot

/-! # Certification throughout a logarithmic turn window -/
namespace LateChord.Anchor
open Quartic75
noncomputable section
set_option autoImplicit false

variable {l t a b u v tol : ℝ}

theorem turn_of_scale (ht : tau t < 3/100) : 92/100 < r t ∧ r t < 93/100 := by
  have hp : 0 < (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  unfold r
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [Chart.q_bounds.1, Chart.q_bounds.2, tau_pos t, ht]

private theorem tau_dist (ht : |l-t| ≤ 1/10^38) :
    |tau l - tau t| ≤ 2/10^38 * tau t := by
  have he : tau l - tau t = (Real.exp (l-t) - 1)*tau t := by
    have hp := Real.exp_pos t
    unfold tau
    rw [Real.exp_sub]
    field_simp
  rw [he, abs_mul, abs_of_pos (tau_pos t)]
  apply mul_le_mul_of_nonneg_right _ (tau_pos t).le
  have hh := Real.abs_exp_sub_one_le (show |l-t| ≤ 1 by linarith only [ht])
  linarith only [ht, hh]

/-- The same approximate coordinates remain valid with a relaxed
tolerance throughout the specified window around a probe. -/
theorem nearby (P : Anchor l a b u v tol) (hu : tol ≤ 1/10^70)
    (hs : tau l < 29/1000) (ht : |l-t| ≤ 1/10^38) :
    Anchor t a b u v (1/10^37) := by
  have hd := tau_dist ht
  have hscale : tau t < 3/100 := by linarith only [(abs_le.mp hd).1, hs]
  have h0 : tau l ≤ 2*tau t := by linarith only [(abs_le.mp hd).2, tau_pos t]
  have hq : 1 ≤ (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  have hv : |r l - r t| ≤ 2/10^38 := by
    have he : r l - r t = (tau l - tau t) / (Data.q:ℝ) := by unfold r; ring
    rw [he, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hq)]
    exact (div_le_self (abs_nonneg _) hq).trans (by linarith only [hd, hscale])
  have hQ {c s : ℝ} (hm : 0 ≤ s ∧ s ≤ 1) (he : |Q c - z l s| ≤ tol) :
      |Q c - z t s| ≤ 1/10^37 := by
    have h₁ : |z l s - z t s| ≤ |r l - r t| := by
      unfold z
      rw [← sub_mul, abs_mul, abs_of_nonneg (by nlinarith only [hm.1,hm.2] : 0 ≤ 1-s^2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (sq_nonneg _))
    linarith only [abs_sub_le (Q c) (z l s) (z t s), he, h₁, hv, hu]
  have hK {c s : ℝ} (he : |K c * J s - tau l| ≤ tau l*tol) :
      |K c * J s - tau t| ≤ tau t*(1/10^37) := by
    have he' := mul_le_mul h0 hu P.tol_pos.le (by linarith only [tau_pos t])
    linarith only [abs_sub_le (K c * J s) (tau l) (tau t), he, he', hd, tau_pos t]
  exact {
    tol_pos := by positivity
    tol_le := le_rfl
    scale := hscale
    turn := turn_of_scale hscale
    left := P.left
    right := P.right
    leftK := P.leftK
    rightK := P.rightK
    lower := P.lower
    upper := P.upper
    la := hQ ⟨by linarith only [P.lower.1], by linarith only [P.lower.2]⟩ P.la
    ka := hK P.ka
    lb := hQ ⟨by linarith only [P.upper.1], by linarith only [P.upper.2]⟩ P.lb
    kb := hK P.kb }

theorem window (P : Anchor l a b u v tol) (hu : tol ≤ 1/10^70)
    (hs : tau l < 29/1000) (ht : |l-t| ≤ 1/10^38) : Good t :=
  (P.nearby hu hs ht).good

#print axioms nearby
#print axioms window

end
end LateChord.Anchor
