import Quartic77.Full.FOLamControl
import Quartic77.Full.FOClear

/-! # Uniform bounds for the angular parametrization and its first derivatives -/
namespace Full77
open Quartic77.Fixed Set Function
noncomputable section
set_option autoImplicit false

private theorem base {u : ℝ → ℝ} {C : ℝ} (hu : ContDiff ℝ 4 u) (hc : ∀ t, |u t| ≤ C) :
    Ctrl (fun _ t _ => u t) C := by
  have hp := (abs_nonneg (u 0)).trans (hc 0)
  refine ⟨fun _ t h _ => ((hu.of_le (by norm_num)).comp contDiff_fst).contDiffAt,
    fun _ t _ _ => hc t, ?_, ?_, ?_⟩
  · intros
    simpa only [Cap75.d2,deriv_const,abs_zero] using hp
  · intros
    simpa only [sub_self,abs_zero] using mul_nonneg hp tiny_pos.le
  · intros
    simpa only [Cap75.d2,deriv_const,sub_self,abs_zero] using mul_nonneg hp tiny_pos.le

private theorem Babs (t : ℝ) : |ang.B₁ t| ≤ 1 ∧ |ang.B₂ t| ≤ 1 := by
  have he : (ang.B₁ t)^2+(ang.B₂ t)^2 = J0 := ang_J t
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    nlinarith only [he,J0_bounds.2,sq_nonneg (ang.B₁ t),sq_nonneg (ang.B₂ t)]

private theorem b1c : Ctrl (fun _ t _ => ang.B₁ t) 1 := base ang_good.first (fun t => (Babs t).1)
private theorem b2c : Ctrl (fun _ t _ => ang.B₂ t) 1 := base ang_good.second (fun t => (Babs t).2)
private theorem jc : Ctrl (fun _ t _ => ang.J t) 1 := by
  apply base ang_good.J_smooth
  intro t
  rw [ang_J,abs_of_pos J0_pos]
  linarith only [J0_bounds.2]
private theorem lc : Ctrl (fun _ t _ => ang.L t) 1 := by
  apply base ang_good.L_smooth
  intro t
  rw [abs_of_pos (ang_good.L_pos t)]
  have hb := (div_lt_iff₀ (ang_good.pos t)).mp (ang_good.C_bounds t).2
  rw [ang_J] at hb
  linarith only [hb,J0_bounds.2]

private theorem Lder (t : ℝ) : deriv ang.L t = 2*(q-p)*ang.B₁ t*ang.B₂ t := by
  have hd := (((ang_B₁ t).pow 2).const_mul p).add (((ang_B₂ t).pow 2).const_mul q)
  have he : HasDerivAt ang.L (2*(q-p)*ang.B₁ t*ang.B₂ t) t := hd.congr_deriv (by ring)
  exact he.deriv

private theorem jder (t : ℝ) : deriv ang.J t = 0 := by
  rw [show ang.J = (fun _ => J0) from funext ang_J, deriv_const]

private theorem ldc : Ctrl (fun _ t _ => deriv ang.L t) (10^3) := by
  have hu : |2*(q-p)| ≤ 30 := abs_le.mpr ⟨by linarith only [q_bounds.1,p_bounds.2],
    by linarith only [q_bounds.2,p_bounds.1]⟩
  apply (((Ctrl.const hu).mul b1c).mul b2c |>.mono (D:=10^3) (by norm_num)).congr
  intro _ t _ _
  exact (Lder t).symm

private theorem mc : Ctrl (fun _ _ _ => Chart.m) 3000 :=
  Ctrl.const (by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2])
private theorem cc : Ctrl (fun _ _ _ => c) 1 := Ctrl.const (by
  rw [abs_le]; constructor <;> linarith only [c_bounds.1,c_bounds.2])
private theorem ec : Ctrl (fun _ _ _ => e) 1 := Ctrl.const (by
  rw [abs_le]; constructor <;> linarith only [e_bounds.1,e_bounds.2])
private theorem one : Ctrl (fun _ _ _ => 1) 1 := Ctrl.const (by norm_num)
private theorem half : Ctrl (fun _ _ _ => (2:ℝ)⁻¹) 1 := Ctrl.const (by norm_num)

private theorem qc : Ctrl (fun _ => Q) (10^14) :=
  ((one.sub (jc.mul lam_ctrl.sq)).mono (by norm_num)).congr (fun _ t h _ => (ang.Q_eq t h).symm)
private theorem kc : Ctrl (fun _ => K) (10^14) :=
  ((one.sub (lc.mul lam_ctrl.sq)).mono (by norm_num)).congr (fun _ t h _ => (ang.K_eq t h).symm)
private theorem dc : Ctrl (fun _ => ang.den) (10^19) :=
  (((mc.mul jc).mul kc).add (lc.mul qc)).mono (by norm_num)

private theorem di : Ctrl (fun _ t h => (ang.den t h)⁻¹) (10^40) := by
  have hl : ∀ (_ : Bool) t h, h ∈ strip → 1/(1:ℝ) ≤ ang.den t h := by
    intro _ t h hh
    have hb := (ang_safe t (strip_band hh)).den_lower
    rw [← ang.Q_eq,← ang.K_eq] at hb
    exact (show 1/(1:ℝ) ≤ 2 by norm_num).trans hb
  exact (dc.inv (by norm_num) hl).mono (by norm_num)

private theorem li : Ctrl (fun _ t h => (ang.lam t h)⁻¹) (10^15) :=
  (lam_ctrl.inv (k:=3) (by norm_num)
    (fun _ t _ hh => (show 1/(3:ℝ) ≤ 4/10 by norm_num).trans (ang_safe t (strip_band hh)).vlo)).mono
    (by norm_num)

private theorem l1c : Ctrl (fun _ => d1 ang.lam) (10^94) := by
  apply (((lam_ctrl.neg.mul (ldc.mul qc)).mul (di.mul half)).mono (D:=10^94) (by norm_num)).congr
  intro _ t h hh
  rw [ang_good.lam_1 t (strip_band hh), jder,zero_mul,zero_mul,zero_add,div_eq_mul_inv,mul_inv_rev]

private theorem l2c : Ctrl (fun _ => d2 ang.lam) (10^94) := by
  apply ((((mc.neg.mul qc).mul kc).mul (di.mul (li.mul half))).mono (D:=10^94) (by norm_num)).congr
  intro _ t h hh
  rw [ang_good.lam_2 t (strip_band hh),div_eq_mul_inv,mul_inv_rev,mul_inv_rev]

private theorem U0c : Ctrl (fun _ => U) (10^96) :=
  (lam_ctrl.mul b1c).mono (by norm_num)
private theorem U1c : Ctrl (fun _ => d1 U) (10^96) := by
  apply (((l1c.mul b1c).add (lam_ctrl.mul b2c.neg)).mono (D:=10^96) (by norm_num)).congr
  intro _ t h hh
  exact ((ang_good.U_1 t (strip_band hh)).trans (by rw [(ang_B₁ t).deriv])).symm
private theorem U2c : Ctrl (fun _ => d2 U) (10^96) :=
  ((l2c.mul b1c).mono (by norm_num)).congr (fun _ t _ hh => (ang_good.U_2 t (strip_band hh)).symm)

private theorem W0c : Ctrl (fun _ => W) (10^96) :=
  (lam_ctrl.mul b2c).mono (by norm_num)
private theorem W1c : Ctrl (fun _ => d1 W) (10^96) := by
  apply (((l1c.mul b2c).add (lam_ctrl.mul b1c)).mono (D:=10^96) (by norm_num)).congr
  intro _ t h hh
  exact ((ang_good.W_1 t (strip_band hh)).trans (by rw [(ang_B₂ t).deriv])).symm
private theorem W2c : Ctrl (fun _ => d2 W) (10^96) :=
  ((l2c.mul b2c).mono (by norm_num)).congr (fun _ t _ hh => (ang_good.W_2 t (strip_band hh)).symm)

theorem U_ctrl : Ctrl (fun _ => U) (10^100) :=
  U0c.mono (by norm_num)

theorem W_ctrl : Ctrl (fun _ => W) (10^100) :=
  W0c.mono (by norm_num)

theorem x_ctrl : Ctrl (fun _ => x) (10^100) :=
  ((cc.mul U0c).add (ec.mul W0c)).mono (by norm_num)

theorem y_ctrl : Ctrl (fun _ => y) (10^100) :=
  ((ec.neg.mul U0c).add (cc.mul W0c)).mono (by norm_num)

theorem U1_ctrl : Ctrl (fun _ => d1 U) (10^100) :=
  U1c.mono (by norm_num)

theorem W1_ctrl : Ctrl (fun _ => d1 W) (10^100) :=
  W1c.mono (by norm_num)

theorem x1_ctrl : Ctrl (fun _ => d1 x) (10^100) :=
  (((cc.mul U1c).add (ec.mul W1c)).mono (by norm_num)).congr
    (fun _ t _ hh => (ang_good.x_1 t (strip_band hh)).symm)

theorem y1_ctrl : Ctrl (fun _ => d1 y) (10^100) :=
  (((ec.neg.mul U1c).add (cc.mul W1c)).mono (by norm_num)).congr
    (fun _ t _ hh => (ang_good.y_1 t (strip_band hh)).symm)

theorem U2_ctrl : Ctrl (fun _ => d2 U) (10^100) :=
  U2c.mono (by norm_num)

theorem W2_ctrl : Ctrl (fun _ => d2 W) (10^100) :=
  W2c.mono (by norm_num)

theorem x2_ctrl : Ctrl (fun _ => d2 x) (10^100) :=
  (((cc.mul U2c).add (ec.mul W2c)).mono (by norm_num)).congr
    (fun _ t _ hh => (ang_good.x_2 t (strip_band hh)).symm)

theorem y2_ctrl : Ctrl (fun _ => d2 y) (10^100) :=
  (((ec.neg.mul U2c).add (cc.mul W2c)).mono (by norm_num)).congr
    (fun _ t _ hh => (ang_good.y_2 t (strip_band hh)).symm)

theorem Q_ctrl : Ctrl (fun _ => Q) (10^100) := qc.mono (by norm_num)
theorem K_ctrl : Ctrl (fun _ => K) (10^100) := kc.mono (by norm_num)

#print axioms U2_ctrl
#print axioms x1_ctrl
end
end Full77
