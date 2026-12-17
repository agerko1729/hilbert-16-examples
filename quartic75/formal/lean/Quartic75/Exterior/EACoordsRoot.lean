import Quartic75.Exterior.EACoordsBase

/-! # The two ray intersections with the exterior ellipse -/
namespace Annular75.Coords
open Quartic75
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u r : ℝ}

private lemma ellipse_norm {x y : ℝ} (h : p*x^2+q*y^2=1) :
    79/1000 ≤ x^2+y^2 ∧ x^2+y^2 ≤ 976/1000 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.2.le (sq_nonneg x),
      mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg y),h,sq_nonneg x]
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.1.le (sq_nonneg x),
      mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg y),h,sq_nonneg y]

private lemma radial_norm (hr : r = lam0 j u ∨ r = -lam1 j u) :
    79/1000 ≤ d^2-2*d*ny j u*r+r^2 ∧ d^2-2*d*ny j u*r+r^2 ≤ 976/1000 := by
  rw [← radial_sq]
  apply ellipse_norm
  rw [← sub_eq_zero,ellipse_poly,← factor]
  rcases hr with h|h <;> simp [h]

private lemma rd_bounds (hr : r = lam0 j u ∨ r = -lam1 j u) :
    2/100 ≤ |r| ∧ |r| ≤ 13/10 := by
  obtain ⟨hl,hu⟩ := radial_norm hr
  have hp : 0 ≤ d := by linarith only [d_bounds.1]
  have hh : |d*ny j u*r| ≤ 258/1000 * |r| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hp (ny_bound j u)).trans d_bounds.2.le) (abs_nonneg _)
  constructor
  · nlinarith only [hl,(abs_le.mp hh).1,abs_nonneg r,sq_abs r,d_bounds.2,hp]
  · nlinarith only [hu,(abs_le.mp hh).2,abs_nonneg r,sq_abs r,sq_nonneg d]

theorem lam0_bounds (j : Bool) (u : ℝ) : 2/100 ≤ lam0 j u ∧ lam0 j u ≤ 13/10 := by
  have h := rd_bounds (j:=j) (u:=u) (Or.inl rfl)
  rwa [abs_of_pos (lam_pos j u).1] at h

theorem lam1_bounds (j : Bool) (u : ℝ) : 2/100 ≤ lam1 j u ∧ lam1 j u ≤ 13/10 := by
  have h := rd_bounds (j:=j) (u:=u) (Or.inr rfl)
  rwa [abs_neg,abs_of_pos (lam_pos j u).2] at h

theorem R0_bounds (j : Bool) (u : ℝ) : 24/1000 ≤ R0 j u ∧ R0 j u ≤ 921/1000 := by
  have h := radial_norm (j:=j) (u:=u) (Or.inl rfl)
  unfold R0
  constructor <;> linarith only [h.1,h.2]

theorem D0_sq (j : Bool) (u : ℝ) : D0 j u^2 = 1-d^2+d^2*(ny j u)^2-R0 j u := by
  unfold D0 R0
  ring

theorem base_upper (j : Bool) (u : ℝ) : 1-d^2+d^2*(ny j u)^2 ≤ 1 := by
  have h : ny j u^2 ≤ 1 := by linarith only [unit j u,sq_nonneg (nx j u)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d)]

theorem D0_bounds (j : Bool) (u : ℝ) : 1/10 ≤ D0 j u ∧ D0 j u ≤ 1 := by
  have h := R0_bounds j u
  have ht : d^2 ≤ 68/1000 := by nlinarith only [d_bounds.1,d_bounds.2]
  have hp : 0 < D0 j u := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (lam_pos j u).1.le
    unfold D0 at hh
    unfold R0 at h
    linarith only [h.2,ht,hh,sq_nonneg (lam0 j u)]
  constructor
  · nlinarith only [D0_sq j u,ht,h.2,hp,mul_nonneg (sq_nonneg d) (sq_nonneg (ny j u))]
  · nlinarith only [D0_sq j u,h.1,base_upper j u]

end
end Annular75.Coords
