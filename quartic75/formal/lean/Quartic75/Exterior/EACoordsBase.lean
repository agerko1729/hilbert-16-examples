import Quartic75.Exterior.EAData

/-! # Quadratic forms on a ray of the annular chart -/
namespace Annular75.Coords
open Quartic75
noncomputable section
set_option autoImplicit false

theorem unit (j : Bool) (u : ℝ) : nx j u ^ 2 + ny j u ^ 2 = 1 := by
  have hp : 0 < 1+u^2 := by positivity
  cases j <;> simp only [nx,ny,sgn,Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring

theorem rotation : c^2+e^2 = 1 := Chart.unit_rotation

theorem rotated (j : Bool) (u : ℝ) : nu j u ^ 2 + nw j u ^ 2 = 1 := by
  unfold nu nw
  linear_combination (nx j u^2+ny j u^2)*rotation + unit j u

theorem nx_bound (j : Bool) (u : ℝ) : |nx j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [unit j u,sq_nonneg (ny j u)]

theorem ny_bound (j : Bool) (u : ℝ) : |ny j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [unit j u,sq_nonneg (nx j u)]

theorem nu_bound (j : Bool) (u : ℝ) : |nu j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [rotated j u,sq_nonneg (nw j u)]

theorem nw_bound (j : Bool) (u : ℝ) : |nw j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [rotated j u,sq_nonneg (nu j u)]

theorem radial_sq (j : Bool) (u r : ℝ) :
    (d*e+r*nu j u)^2 + (-(d*c)+r*nw j u)^2 = d^2-2*d*ny j u*r+r^2 := by
  have hn : e*nu j u - c*nw j u = -ny j u := by
    unfold nu nw
    linear_combination -ny j u*rotation
  linear_combination d^2*rotation + 2*d*r*hn + r^2*(rotated j u)

theorem ellipse_poly (j : Bool) (u r : ℝ) :
    p*(d*e+r*nu j u)^2 + q*(-(d*c)+r*nw j u)^2 - 1 = a j u*r^2-2*t j u*r-k0 := by
  unfold a t k0
  ring

theorem Uid (j : Bool) (w u : ℝ) : Aux.U (point j w u).1 (point j w u).2 = U j w u := by
  change c*(lam j w u*nx j u)-e*(-d+lam j w u*ny j u) = _
  unfold U nu
  ring

theorem Wid (j : Bool) (w u : ℝ) : Aux.W (point j w u).1 (point j w u).2 = W j w u := by
  change e*(lam j w u*nx j u)+c*(-d+lam j w u*ny j u) = _
  unfold W nw
  ring

theorem a_bounds (j : Bool) (u : ℝ) : 1 ≤ a j u ∧ a j u ≤ 13 := by
  have h := rotated j u
  have hv := sq_nonneg (nu j u)
  have hw := sq_nonneg (nw j u)
  unfold a
  constructor
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.1.le hv,
      mul_le_mul_of_nonneg_right q_bounds.1.le hw,h,hv,hw]
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.2.le hv,
      mul_le_mul_of_nonneg_right q_bounds.2.le hw,h,hv,hw]

theorem k0_bounds : 26/100 ≤ k0 ∧ k0 ≤ 28/100 := by
  obtain ⟨pl,pu⟩ := p_sharp
  obtain ⟨ql,qu⟩ := q_sharp
  obtain ⟨el,eu⟩ := e_sharp
  obtain ⟨cl,cu⟩ := c_sharp
  obtain ⟨dl,du⟩ := d_sharp
  have pp : 0 ≤ p := (by linarith only [pl])
  have qp : 0 ≤ q := (by linarith only [ql])
  have ep : 0 ≤ e := (by linarith only [el])
  have cp : 0 ≤ c := (by linarith only [cl])
  have dp : 0 ≤ d := (by linarith only [dl])
  unfold k0
  constructor
  · calc
      _ ≤ (1:ℝ)-(102575235/10^8*(36479145/10^8)^2+1253180009/10^8*(93108927/10^8)^2)*
        (25761979/10^8)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1:ℝ)-(102575234/10^8*(36479143/10^8)^2+1253180008/10^8*(93108925/10^8)^2)*
        (25761978/10^8)^2 := by gcongr
      _ ≤ _ := by norm_num

theorem root_sq (j : Bool) (u : ℝ) : root j u ^2 = (t j u)^2 + a j u*k0 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg
    (le_trans (by norm_num) (a_bounds j u).1) (le_trans (by norm_num) k0_bounds.1)))

theorem root_lower (j : Bool) (u : ℝ) : 1/2 ≤ root j u := by
  have h : 0 ≤ root j u := Real.sqrt_nonneg _
  have hh := mul_le_mul (a_bounds j u).1 k0_bounds.1 (by norm_num)
    (le_trans (by norm_num) (a_bounds j u).1)
  nlinarith only [h,hh,root_sq j u,sq_nonneg (t j u)]

theorem lam_pos (j : Bool) (u : ℝ) : 0 < lam0 j u ∧ 0 < lam1 j u := by
  have ha : 0 < a j u := lt_of_lt_of_le (by norm_num) (a_bounds j u).1
  have hp := mul_pos ha (lt_of_lt_of_le (by norm_num) k0_bounds.1)
  have h := root_lower j u
  have hh := root_sq j u
  unfold lam0 lam1
  constructor <;> apply div_pos _ ha <;> nlinarith only [hp,h,hh]

theorem factor (j : Bool) (u r : ℝ) :
    a j u*(r-lam0 j u)*(r+lam1 j u) = a j u*r^2-2*t j u*r-k0 := by
  have ha : a j u ≠ 0 := by linarith only [(a_bounds j u).1]
  unfold lam0 lam1
  field_simp
  linear_combination -root_sq j u

end
end Annular75.Coords
