import Quartic75.Deep.DPData

/-!
# Endpoint residuals in the turn coordinate

The conic residual is absolute for Q and relative to the value of
K at the turn for the second equation. This keeps the logarithmic
height error uniform at a left contact very close to the ellipse.
-/
namespace DeepChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

structure Anchor (l a b u v tol : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_le : tol ≤ 1/10^178
  scale : tau l < 3/100
  turn : 92/100 < r l ∧ r l < 93/100
  left : -1168/10000 < a ∧ a < -1057/10000
  right : 538/1000 < b ∧ b < 540/1000
  leftK : 1/10^115 < K a
  rightK : 45/100 < K b ∧ K b < 614/1000
  lower : 25/10000 < u ∧ u < 15/1000
  upper : 545/1000 < v ∧ v < 5499/10000
  la : |Q a - z l u| ≤ tol
  ka : |K a * J u - tau l| ≤ tau l*tol
  lb : |Q b - z l v| ≤ tol
  kb : |K b * J v - tau l| ≤ tau l*tol
  small : 15/10^116 < tau l ∧ tau l < 17/10^116

namespace Anchor
variable {l a b u v tol t s : ℝ}

private theorem log_lip {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2*|x-y| := by
  have aux {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
      Real.log x - Real.log y ≤ 2*|x-y| := by
    have hp : 0 < x := by linarith only [hx]
    have hq : 0 < y := by linarith only [hy]
    rw [← Real.log_div hp.ne' hq.ne']
    calc
      _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/(1/2) := div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hy
      _ = _ := by ring
  have ha := aux hy hx
  rw [abs_sub_comm y x] at ha
  exact abs_le.mpr ⟨by linarith only [ha], aux hx hy⟩

private theorem height_error (P : Anchor l a b u v tol)
    (hs : 0 ≤ s ∧ s ≤ 55/100) (hk : 0 < K t)
    (hQ : |Q t - z l s| ≤ tol) (hK : |K t * J s - tau l| ≤ tau l*tol) :
    |Dyadic.Contact.height t - (Chart.T - h l)| ≤ 4*tol := by
  have hr : 0 < r l := by linarith only [P.turn.1]
  have hh : 69/100 ≤ 1-s^2 := by nlinarith only [hs.1,hs.2]
  have hz : 6/10 ≤ z l s := by
    unfold z
    linarith only [mul_le_mul P.turn.1.le hh (by norm_num) hr.le]
  have hq : 1/2 ≤ Q t := by linarith only [hz, (abs_le.mp hQ).1, P.tol_le]
  let c := K t * J s / tau l
  have hc : |c - 1| ≤ tol := by
    have ht := tau_pos l
    rw [show c - 1 = (K t * J s - tau l) / tau l by unfold c; field_simp,
      abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm tol]
    exact hK
  have hc' : 1/2 ≤ c := by linarith only [(abs_le.mp hc).1,P.tol_le]
  have h₁ := log_lip hq (show 1/2 ≤ z l s by linarith only [hz])
  have h₂ := log_lip hc' (by norm_num : (1/2:ℝ) ≤ 1)
  rw [Real.log_one, sub_zero] at h₂
  have he : Dyadic.Contact.height t - (Chart.T-h l) =
      Real.log (Q t) - Real.log (z l s) + Real.log c / Chart.m := by
    have h0 : 0 < 1-s^2 := by linarith only [hh]
    change Real.log (Q t) + Real.log (K t) / Chart.m - (Chart.T-h l) = _
    rw [h, z, Real.log_mul hr.ne' h0.ne', show c=K t*J s/tau l from rfl,
      Real.log_div (mul_ne_zero hk.ne' (J_pos s).ne') (tau_pos l).ne',
      Real.log_mul hk.ne' (J_pos s).ne', J, tau, Real.log_exp, Real.log_exp]
    have hm := Chart.m_pos.ne'
    field_simp
    ring
  rw [he]
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  have hf : |Real.log c / Chart.m| ≤ |Real.log c| := by
    rw [abs_div, abs_of_pos Chart.m_pos]
    exact div_le_self (abs_nonneg _) hm
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂,hf,hQ,hc])

theorem left_height (P : Anchor l a b u v tol) :
    |Dyadic.Contact.height a - (Chart.T-h l)| ≤ 4*tol :=
  height_error P ⟨by linarith only [P.lower.1], by linarith only [P.lower.2]⟩
    (by linarith only [P.leftK]) P.la P.ka

theorem right_height (P : Anchor l a b u v tol) :
    |Dyadic.Contact.height b - (Chart.T-h l)| ≤ 4*tol :=
  height_error P ⟨by linarith only [P.upper.1], by linarith only [P.upper.2]⟩
    (by linarith only [P.rightK.1]) P.lb P.kb

theorem K_left (P : Anchor l a b u v tol) : tau l/2 ≤ K a := by
  have hm : J u ≤ 1 := by
    unfold J
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le
    exact Real.log_nonpos (by nlinarith only [P.lower.1,P.lower.2])
      (sub_le_self _ (sq_nonneg _))
  have hd := mul_le_of_le_one_right (show 0 ≤ K a by linarith only [P.leftK]) hm
  have ht := mul_le_mul_of_nonneg_left (show tol ≤ 1/2 by linarith only [P.tol_le]) (tau_pos l).le
  linarith only [hd,ht,(abs_le.mp P.ka).1]

#print axioms left_height

end Anchor
end
end DeepChord
