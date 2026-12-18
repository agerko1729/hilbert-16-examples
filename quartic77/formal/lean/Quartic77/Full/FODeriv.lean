import Quartic77.Full.FOCart

/-! # Two partial derivatives of the radius and the resulting planar directions -/
namespace Full77.Rays.Regular
open Quartic77.Fixed Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem lam_1 : d1 r.lam t h =
    -r.lam t h*(deriv r.J t*Chart.m*r.K t h+deriv r.L t*r.Q t h)/(2*r.den t h) := by
  have hv := d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))
  have hj := (G.J_smooth.differentiable (by norm_num) t).hasDerivAt
  have hl := (G.L_smooth.differentiable (by norm_num) t).hasDerivAt
  have hp := (G.Q_pos t hh).ne'
  have hk := (G.K_pos t hh).ne'
  have hq := ((hj.mul (hv.pow 2)).const_sub 1).log (show 1-r.J t*r.lam t h^2 ≠ 0 by rwa [← Q_eq])
  have hr := ((hl.mul (hv.pow 2)).const_sub 1).log (show 1-r.L t*r.lam t h^2 ≠ 0 by rwa [← K_eq])
  have he : (fun s => Real.log (1-r.J s*r.lam s h^2) + Real.log (1-r.L s*r.lam s h^2)/Chart.m)
      =ᶠ[𝓝 t] (fun _ => Chart.T+h) := Filter.Eventually.of_forall (fun s => by
        dsimp only
        rw [← Q_eq,← K_eq]
        exact G.height s hh)
  have hd := (hq.add (hr.div_const Chart.m)).unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,← Q_eq,← K_eq] at hd
  field_simp [hp,hk,Chart.m_pos.ne'] at hd
  apply (eq_div_iff (mul_ne_zero (by norm_num) (G.den_pos t hh).ne')).mpr
  apply mul_left_cancel₀ (G.lam_pos t hh).ne'
  unfold den
  linear_combination -hd

theorem lam_2 : d2 r.lam t h = -Chart.m*r.Q t h*r.K t h/(2*r.lam t h*r.den t h) := by
  have hv := d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))
  have hp := (G.Q_pos t hh).ne'
  have hk := (G.K_pos t hh).ne'
  have hq := (((hv.pow 2).const_mul (r.J t)).const_sub 1).log (show 1-r.J t*r.lam t h^2 ≠ 0 by rwa [← Q_eq])
  have hr := (((hv.pow 2).const_mul (r.L t)).const_sub 1).log (show 1-r.L t*r.lam t h^2 ≠ 0 by rwa [← K_eq])
  have he : (fun s => Real.log (1-r.J t*r.lam t s^2) + Real.log (1-r.L t*r.lam t s^2)/Chart.m)
      =ᶠ[𝓝 h] (fun s => Chart.T+s) := by
    filter_upwards [show band ∈ 𝓝 h from isOpen_Ioo.mem_nhds hh] with s hs
    rw [← Q_eq,← K_eq]
    exact G.height t hs
  have hd := (hq.add (hr.div_const Chart.m)).unique (((hasDerivAt_id' h).const_add Chart.T).congr_of_eventuallyEq he)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,← Q_eq,← K_eq] at hd
  field_simp [hp,hk,Chart.m_pos.ne'] at hd
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (G.lam_pos t hh).ne') (G.den_pos t hh).ne')).mpr
  unfold den
  linear_combination -hd

theorem lam_2_neg : d2 r.lam t h < 0 := by
  rw [G.lam_2 t hh]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos Chart.m_pos) (G.Q_pos t hh)) (G.K_pos t hh))
    (mul_pos (mul_pos (by norm_num) (G.lam_pos t hh)) (G.den_pos t hh))

theorem U_1 : d1 r.U t h = d1 r.lam t h*r.B₁ t+r.lam t h*deriv r.B₁ t :=
  ((d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul
    (G.first.differentiable (by norm_num) t).hasDerivAt).deriv

theorem U_2 : d2 r.U t h = d2 r.lam t h*r.B₁ t :=
  ((d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul_const (r.B₁ t)).deriv

theorem W_1 : d1 r.W t h = d1 r.lam t h*r.B₂ t+r.lam t h*deriv r.B₂ t :=
  ((d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul
    (G.second.differentiable (by norm_num) t).hasDerivAt).deriv

theorem W_2 : d2 r.W t h = d2 r.lam t h*r.B₂ t :=
  ((d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul_const (r.B₂ t)).deriv

theorem x_1 : d1 r.x t h = c*d1 r.U t h+e*d1 r.W t h :=
  (((d1_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul c).add
   ((d1_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul e)).deriv

theorem x_2 : d2 r.x t h = c*d2 r.U t h+e*d2 r.W t h :=
  (((d2_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul c).add
   ((d2_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul e)).deriv

theorem y_1 : d1 r.y t h = (-e)*d1 r.U t h+c*d1 r.W t h :=
  (((d1_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul (-e)).add
   ((d1_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul c)).deriv

theorem y_2 : d2 r.y t h = (-e)*d2 r.U t h+c*d2 r.W t h :=
  (((d2_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul (-e)).add
   ((d2_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul c)).deriv

end
end Full77.Rays.Regular

namespace Full77
noncomputable section
theorem ang_wedge (t : ℝ) {h : ℝ} (hh : h ∈ band) :
    d2 x t h*d1 y t h - d2 y t h*d1 x t h < 0 := by
  change d2 ang.x t h*d1 ang.y t h-d2 ang.y t h*d1 ang.x t h < 0
  rw [ang_good.x_1 t hh,ang_good.y_1 t hh,ang_good.x_2 t hh,ang_good.y_2 t hh,
    ang_good.U_1 t hh,ang_good.W_1 t hh,ang_good.U_2 t hh,ang_good.W_2 t hh,
    (ang_B₁ t).deriv,(ang_B₂ t).deriv]
  calc
    _ = (c^2+e^2)*(ang.J t*ang.lam t h)*d2 ang.lam t h := by unfold Rays.J; ring
    _ < 0 := by
      rw [rot,one_mul]
      exact mul_neg_of_pos_of_neg (mul_pos (ang_good.pos t) (ang_good.lam_pos t hh)) (ang_good.lam_2_neg t hh)

#print axioms ang_wedge
end
end Full77
