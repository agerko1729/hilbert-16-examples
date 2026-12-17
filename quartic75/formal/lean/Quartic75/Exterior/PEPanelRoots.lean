import Quartic75.Exterior.PEPanelEllipseBase

/-! # Stability of the positive square roots on the axis panels -/
namespace PeakEarly.Verify
noncomputable section
open Quartic75 Set
set_option autoImplicit false

theorem axis_lower {z : ℝ} (hz : 8/100 ≤ z) (hu : z ≤ 9201/10000) :
    1/1000 ≤ ue z ∧ 1/1000 ≤ we z := by
  have hq := mul_le_mul_of_nonneg_left hu Peak75.Coords.q_pos.le
  have hp := mul_le_mul_of_nonneg_left hz Peak75.Coords.p_pos.le
  unfold ue we
  constructor <;> apply Real.le_sqrt_of_sq_le <;>
    apply (le_div_iff₀ Dyadic.ChordForm.delta_pos).mpr <;>
    linarith only [hp,hq,Peak75.p_bounds.2,Peak75.q_bounds.1,PKChord.delta_range.2]

theorem root_error {a v tol : ℝ} (ha : 0 ≤ a) (hv : 1/1000 ≤ Real.sqrt (v/delta))
    (he : |delta*a^2-v| ≤ tol) : |a-Real.sqrt (v/delta)| ≤ 1000*tol := by
  let b := Real.sqrt (v/delta)
  have hh : 0 < b := lt_of_lt_of_le (by norm_num) hv
  have hs : b^2 = v/delta := Real.sq_sqrt (Real.sqrt_pos.mp hh).le
  have hd : 1/1000 ≤ delta*(a+b) := by
    have hu : 1 ≤ delta := by linarith only [PKChord.delta_range.1]
    exact le_trans (show 1/1000 ≤ a+b from le_trans hv (le_add_of_nonneg_left ha))
      (le_mul_of_one_le_left (add_nonneg ha hh.le) hu)
  rw [show delta*a^2-v = delta*(a+b)*(a-b) by
    linear_combination (eq_div_iff Dyadic.ChordForm.delta_pos.ne').mp hs,
    abs_mul,abs_of_nonneg (show 0 ≤ delta*(a+b) by linarith only [hd])] at he
  change |a-b| ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right hd (abs_nonneg (a-b))]

theorem Roots.errors {z e b : ℝ} (hr : Roots z e b) (hz : 8/100 ≤ z) (hu : z ≤ 9201/10000) :
    |e-ue z| ≤ 1000*tol ∧ |b-we z| ≤ 1000*tol :=
  ⟨root_error hr.ep (axis_lower hz hu).1 hr.eu,root_error hr.bp (axis_lower hz hu).2 hr.ew⟩

end
end PeakEarly.Verify
