import Quartic77.Full.FOGradient
import Quartic77.Full.FOCtrl

namespace Full77
open Quartic77.Fixed Set Filter Function Radial
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

theorem ang_safe (t : ℝ) (hh : h ∈ band) : Safe (ang.J t) (ang.L t) (ang.lam t h) := by
  have hj := ang_good.pos t
  have hr := ang_good.lam_pos t hh
  have hv := ang_good.QK_bounds t hh
  have hu := (Radius.spec (ang_good.C_bounds t) hh).1
  have he := ang_good.lam_sq t hh
  have h₁ : 8/10 ≤ (ang.lam t h)^2 := by
    rw [he, le_div_iff₀ hj, ang_J]
    linarith only [hu.1,J0_bounds.2]
  have h₂ : (ang.lam t h)^2 ≤ 11/10 := by
    rw [he, div_le_iff₀ hj, ang_J]
    linarith only [hu.2,J0_bounds.1]
  have hl := (div_lt_iff₀ hj).mp (ang_good.C_bounds t).2
  rw [ang_J] at hl
  refine ⟨?_,?_,(ang_good.L_pos t).le,?_,?_,?_,?_,?_⟩
  · rw [ang_J]; linarith only [J0_bounds.1]
  · rw [ang_J]; linarith only [J0_bounds.2]
  · linarith only [hl,J0_bounds.2]
  · nlinarith only [h₁,hr]
  · nlinarith only [h₂]
  · rw [← ang.Q_eq]; linarith only [hv.1]
  · rw [← ang.K_eq]; linarith only [hv.2.2.1]

theorem Radial.Safe.den_lower {J L v : ℝ} (S : Safe J L v) :
    2 ≤ Chart.m*J*(1-L*v^2)+L*(1-J*v^2) := by
  have h₁ := mul_le_mul Chart.m_bounds.1.le S.Jlo (by norm_num) Chart.m_pos.le
  have h₂ := mul_le_mul h₁ S.Klo (by norm_num) (mul_pos Chart.m_pos S.J_pos).le
  have h₃ := mul_nonneg S.Llo S.Q_pos.le
  linarith only [h₂,h₃]

private abbrev s (t h : ℝ) := speed (ang.J t) (ang.L t) (ang.lam t h)
private abbrev k (t h : ℝ) := acc (ang.J t) (ang.L t) (ang.lam t h)

private theorem second (t : ℝ) (hh : h ∈ band) :
    HasDerivAt (d2 ang.lam t) (-(k t h)/(s t h)^3) h := by
  have ht := ang_safe t hh
  have hp : 0 < s t h := ht.speed_pos
  have hx := d2_has ((ang_good.lam_smooth t hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (s t) (k t h*d2 ang.lam t h) h := ht.speed_der.comp h hx
  have he : d2 ang.lam t =ᶠ[𝓝 h] (fun x => -(s t x)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with u hu
    exact ang_good.lam_inv t hu
  refine (((hd.inv hp.ne').neg.congr_of_eventuallyEq he).congr_deriv ?_)
  rw [show d2 ang.lam t h = -(s t h)⁻¹ from ang_good.lam_inv t hh]
  field_simp

theorem lam_ctrl : Ctrl (fun _ => ang.lam) (10^6) := by
  refine Ctrl.of_single (fun t h hh => (ang_good.lam_smooth t (strip_band hh)).of_le (by norm_num))
    ?_ ?_ (fun t h hh => (second t (strip_band hh)).differentiableAt) ?_
  · intro t h hh
    have ht := ang_safe t (strip_band hh)
    rw [abs_of_pos ht.v_pos]
    linarith only [ht.vhi]
  · intro t h hh
    have ht := ang_safe t (strip_band hh)
    rw [ang_good.lam_inv t (strip_band hh),abs_neg,abs_inv,abs_of_pos ht.speed_pos,← one_div,
      div_le_iff₀ ht.speed_pos]
    linarith only [ht.speed_bounds.1]
  · intro t h hh
    have ht := ang_safe t (strip_band hh)
    have hp : 0 < s t h := ht.speed_pos
    have hb : 0 ≤ k t h ∧ k t h ≤ 20 := ht.acc_bounds
    have hs : (1/25:ℝ)^3 ≤ (s t h)^3 := pow_le_pow_left₀ (by norm_num) ht.speed_bounds.1 _
    change |deriv (d2 ang.lam t) h| ≤ _
    rw [(second t (strip_band hh)).deriv,abs_div,abs_neg,abs_of_nonneg hb.1,
      abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
    linarith only [hs,hb.2]

end
end Full77
