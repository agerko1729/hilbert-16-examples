import Quartic77.Full.FOData

/-! # Direction and rotation identities of the two parametrizations -/
namespace Full77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {r : Rays}

theorem rot : c^2+e^2 = 1 := Chart.unit_rotation
theorem norm_eq : J0 = xi^2+d^2 := by
  change (c*xi-e*(-d))^2 + (e*xi+c*(-d))^2 = _
  linear_combination (xi^2+d^2)*rot

theorem J0_bounds : 80/1000 < J0 ∧ J0 < 81/1000 := by
  rw [norm_eq]
  obtain ⟨hl,hr⟩ := Quartic77.Fixed.Dyadic.ChordForm.xi_range
  constructor <;> nlinarith only [hl,hr,d_sharp.1,d_sharp.2]

theorem J0_pos : 0 < J0 := lt_trans (by norm_num) J0_bounds.1

theorem ang_J (t : ℝ) : ang.J t = J0 := by
  unfold Rays.J ang J0
  linear_combination (U0^2+W0^2)*Real.sin_sq_add_cos_sq t

theorem rat_J (t : ℝ) : rat.J t = J0*(1+t^2)^2 := by
  unfold Rays.J rat J0
  ring

theorem ang_good : ang.Regular where
  first := by unfold ang; fun_prop
  second := by unfold ang; fun_prop
  pos t := by rw [ang_J]; exact J0_pos

theorem rat_good : rat.Regular where
  first := by unfold rat; fun_prop
  second := by unfold rat; fun_prop
  pos t := by rw [rat_J]; exact mul_pos J0_pos (by positivity)

theorem ang_x (t h : ℝ) : ang.x t h = ang.lam t h*(xi*Real.sin t-d*Real.cos t) := by
  change c*(ang.lam t h*(U0*Real.sin t+W0*Real.cos t)) +
    e*(ang.lam t h*(W0*Real.sin t-U0*Real.cos t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination ang.lam t h*(xi*Real.sin t-d*Real.cos t)*rot

theorem ang_y (t h : ℝ) : ang.y t h = ang.lam t h*(-d*Real.sin t-xi*Real.cos t) := by
  change -e*(ang.lam t h*(U0*Real.sin t+W0*Real.cos t)) +
    c*(ang.lam t h*(W0*Real.sin t-U0*Real.cos t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination ang.lam t h*(-d*Real.sin t-xi*Real.cos t)*rot

theorem ang_B₁ (t : ℝ) : HasDerivAt ang.B₁ (-ang.B₂ t) t := by
  apply (((Real.hasDerivAt_sin t).const_mul U0).add ((Real.hasDerivAt_cos t).const_mul W0)).congr_deriv
  unfold ang; ring
theorem ang_B₂ (t : ℝ) : HasDerivAt ang.B₂ (ang.B₁ t) t := by
  apply (((Real.hasDerivAt_sin t).const_mul W0).sub ((Real.hasDerivAt_cos t).const_mul U0)).congr_deriv
  unfold ang; ring

theorem rat_B₁ (t : ℝ) : HasDerivAt rat.B₁ (-2*U0*t-2*W0) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul U0).sub
    ((hasDerivAt_id' t).const_mul (2*W0))).congr_deriv
  norm_num
  ring
theorem rat_B₂ (t : ℝ) : HasDerivAt rat.B₂ (-2*W0*t+2*U0) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul W0).add
    ((hasDerivAt_id' t).const_mul (2*U0))).congr_deriv
  norm_num
  ring

theorem Rays.Uid (r : Rays) (t h : ℝ) : Aux.U (r.x t h) (r.y t h) = r.U t h := by
  unfold Aux.U Rays.x Rays.y
  linear_combination r.U t h*rot

theorem Rays.Wid (r : Rays) (t h : ℝ) : Aux.W (r.x t h) (r.y t h) = r.W t h := by
  unfold Aux.W Rays.x Rays.y
  linear_combination r.W t h*rot

namespace Rays.Regular
variable (H : r.Regular)
include H

theorem J_smooth : ContDiff ℝ 4 r.J := (H.first.pow 2).add (H.second.pow 2)
theorem L_smooth : ContDiff ℝ 4 r.L :=
  (contDiff_const.mul (H.first.pow 2)).add (contDiff_const.mul (H.second.pow 2))
theorem C_smooth : ContDiff ℝ 4 r.C := H.L_smooth.div H.J_smooth (fun t => (H.pos t).ne')

theorem C_bounds (t : ℝ) : r.C t ∈ Ioo 1 11 := by
  have hpq : p ≤ q := by linarith only [p_bounds.2,q_bounds.1]
  have hl : p*r.J t ≤ r.L t := by
    unfold J L
    linarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg (r.B₂ t))]
  have hu : r.L t ≤ q*r.J t := by
    unfold J L
    linarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg (r.B₁ t))]
  have he : p ≤ r.C t := (le_div_iff₀ (H.pos t)).mpr hl
  have hf : r.C t ≤ q := (div_le_iff₀ (H.pos t)).mpr hu
  constructor <;> linarith only [he,hf,p_bounds.1,q_bounds.2]

theorem L_pos (t : ℝ) : 0 < r.L t := by
  have h : 1 < r.L t/r.J t := (H.C_bounds t).1
  rw [lt_div_iff₀ (H.pos t)] at h
  linarith only [h,H.pos t]

end Rays.Regular
end
end Full77
