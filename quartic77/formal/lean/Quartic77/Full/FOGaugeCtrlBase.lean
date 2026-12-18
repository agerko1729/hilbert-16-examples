import Quartic77.Full.FOCart
import Quartic77.Full.FOCtrl
import Quartic77.Full.FOForm

/-! # Angular factors in the full-oval gauge -/
namespace Full77
open Quartic77.Fixed Function
noncomputable section
set_option autoImplicit false

namespace Gauge
theorem jac (t : ℝ) : ang.det t = J0 := by
  rw [Rays.det,(ang_B₁ t).deriv,(ang_B₂ t).deriv,← ang_J t,Rays.J]
  ring

theorem J_ctrl : Ctrl (fun _ t _ => ang.J t) 1 := by
  have h := Ctrl.const (show |J0| ≤ 1 by rw [abs_of_pos J0_pos];linarith only [J0_bounds.2])
  exact h.congr (fun _ t _ _ => (ang_J t).symm)

theorem jac_ctrl : Ctrl (fun _ t _ => ang.det t) 1 :=
  J_ctrl.congr (fun _ t _ _ => (ang_J t).trans (jac t).symm)

theorem L_size (t : ℝ) : |ang.L t| ≤ 1 := by
  rw [abs_of_pos (ang_good.L_pos t)]
  have h := (div_lt_iff₀ (ang_good.pos t)).mp (ang_good.C_bounds t).2
  rw [ang_J] at h
  linarith only [h,J0_bounds.2]

theorem L_ctrl : Ctrl (fun _ t _ => ang.L t) 1 := by
  apply Ctrl.of_twin
  · intro b t x hx
    have hc : ContDiff ℝ 1 ang.L := ang_good.L_smooth.of_le (by norm_num)
    exact (hc.comp contDiff_fst).contDiffAt
  · intro t x y _ _ _
    exact Cap75.Twin.const tiny_pos.le (L_size t)

theorem den_lower (t h : ℝ) (hh : h ∈ strip) : 1 ≤ ang.den t h := by
  have hs := strip_band hh
  have ha := ang_good.QK_bounds t hs
  have hp := mul_pos (ang_good.L_pos t) (ang_good.Q_pos t hs)
  have hk := mul_le_mul Chart.m_bounds.1.le J0_bounds.1.le (by norm_num) Chart.m_pos.le
  have hz := mul_le_mul hk ha.2.2.1.le (by norm_num) (mul_pos Chart.m_pos J0_pos).le
  rw [Rays.den,ang_J]
  linarith only [hz,hp]
end Gauge
end
end Full77
