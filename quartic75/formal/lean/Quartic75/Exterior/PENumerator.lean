import Quartic75.Exterior.PERegularBounds

/-! # Residuals for the regularized wall density -/
namespace PeakEarly
noncomputable section
open Quartic75
open LowChord.Fractions (sl sr)
set_option autoImplicit false
variable {x v e : ℝ}

def Nreg (x : ℝ) :=
  (LowChord.Fractions.S x - (Data.g:ℝ)*Chart.m*Q' x - sl*Chart.m*Q' x*Q x)*
    (epX true-x) + (sl-sr)*Q x^2

def Dreg (x : ℝ) := Q x^2*(epX true-x)

theorem Dreg_lower (hx : x ∈ Sizes.band) : 1/100 ≤ Dreg x := by
  have hp : 1 ≤ epX true-x := by linarith only [LowChord.ep_right.1,hx.2]
  have hq : 1/100 ≤ Q x^2 := by nlinarith only [(Sizes.Q_both hx).1]
  exact hq.trans (le_mul_of_one_le_right (sq_nonneg _) hp)

theorem regular_formula (hx : x ∈ Sizes.band) : regular x = Nreg x/Dreg x := by
  have hp : epX true-x ≠ 0 := by linarith only [LowChord.ep_right.1,hx.2]
  have hq := (Sizes.Qp hx).ne'
  unfold regular Nreg Dreg
  field_simp

theorem regular_residual (hx : x ∈ Sizes.band) (he : |v*Dreg x-Nreg x| ≤ e) :
    |v-regular x| ≤ 100*e := by
  have hp := Dreg_lower hx
  have hn : 0 < Dreg x := by linarith only [hp]
  have ha : (v-regular x)*Dreg x = v*Dreg x-Nreg x := by
    rw [sub_mul,regular_formula hx,div_mul_cancel₀ _ hn.ne']
  rw [← ha,abs_mul,abs_of_pos hn] at he
  linarith only [he,mul_le_mul_of_nonneg_left hp (abs_nonneg (v-regular x))]

end
end PeakEarly
