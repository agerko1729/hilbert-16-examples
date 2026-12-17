import Quartic75.Late.LLArcRad

/-! # Size of the arc integrand at regular points and at the turn -/
namespace LateChord
noncomputable section
open Quartic75
open Dyadic.ChordForm (H H₁ H₂)
set_option autoImplicit false

namespace ArcSize

theorem prod {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h l (abs_nonneg _) ((abs_nonneg _).trans h)

theorem plus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h l)

theorem minus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add h l)

theorem a0_size : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
theorem a1_size : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
theorem a2_size : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
theorem a3_size : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
theorem a4_size : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
theorem a5_size : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size

theorem m_size : |Chart.m| ≤ 1000 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
theorem m1 : |Chart.m-1| ≤ 1000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
theorem m2 : |Chart.m+3/2| ≤ 1000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]

theorem H_size {a b c z : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hz : |z| ≤ 1) :
    |H a b c z| ≤ 18000 := by
  unfold H
  rw [pow_two]
  exact (plus (plus (prod m1 ha) (prod (prod m_size hb) hz))
    (prod (prod m2 hc) (prod hz hz))).trans (by norm_num)

end ArcSize
open ArcSize

namespace Inside
variable {l s : ℝ} (h : Inside l s)
include h

theorem z_abs : |z l s| ≤ 1 := by rw [abs_of_pos h.z_pos]; exact h.z_range.2
theorem r_abs : |r l| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.turn.1,h.turn.2]
theorem J_abs : |J s| ≤ 1 := by rw [abs_of_pos (J_pos _)]; exact h.J_one
theorem s_abs : |s| ≤ 1 := h.range.le.trans (by norm_num)

theorem z_inv : |(z l s)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr h.z_pos),←one_div,div_le_iff₀ h.z_pos]
  linarith only [h.z_lower]

theorem H1_bound : |H₁ (z l s)| ≤ 10^5 :=
  (H_size a0_size a1_size a2_size h.z_abs).trans (by norm_num)
theorem H2_bound : |H₂ (z l s)| ≤ 10^5 :=
  (H_size a3_size a4_size a5_size h.z_abs).trans (by norm_num)

theorem F_small : |F l s| ≤ 3*10^5 := by
  have hp := prod (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) h.r_abs) h.s_abs) h.J_abs
  have h₁ := H_size a0_size a1_size a2_size h.z_abs
  have h₂ := H_size a3_size a4_size a5_size h.z_abs
  have hq := minus (prod h₂ h.coords.1) (prod h₁ h.coords.2)
  unfold F
  rw [div_eq_mul_inv,←inv_pow,pow_two]
  exact (prod (prod hp hq) (prod h.z_inv h.z_inv)).trans (by norm_num)

theorem F_bound : |F l s| ≤ 10^9 := h.F_small.trans (by norm_num)

end Inside
end
end LateChord
