import Quartic75.Deep.DPArcRad
import Quartic75.Late.LLArcJet

/-! # Size of the arc integrand at regular points and at the turn -/
namespace DeepChord
noncomputable section
open Quartic75
open Dyadic.ChordForm (H H₁ H₂)
set_option autoImplicit false

open LateChord.ArcSize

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

theorem F_weighted : |F l s| ≤ 3*10^5*J s := by
  have hp := prod (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) h.r_abs) h.s_abs) (abs_of_pos (J_pos s)).le
  have h₁ := H_size a0_size a1_size a2_size h.z_abs
  have h₂ := H_size a3_size a4_size a5_size h.z_abs
  have hq := minus (prod h₂ h.coords.1) (prod h₁ h.coords.2)
  unfold F
  rw [div_eq_mul_inv,←inv_pow,pow_two]
  exact (prod (prod hp hq) (prod h.z_inv h.z_inv)).trans (by linarith only [J_pos s])

theorem F_small : |F l s| ≤ 3*10^5 := by linarith only [h.F_weighted,h.J_one]

theorem F_bound : |F l s| ≤ 10^6 * J s := by linarith only [h.F_weighted,J_pos s]

end Inside
end
end DeepChord
