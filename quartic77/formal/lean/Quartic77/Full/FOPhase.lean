import Quartic77.Full.FOPhaseHalf

/-! # The projective half-chart as an increasing reparametrization of the angular chart -/
namespace Full77
open Function Filter
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

theorem phase_der (t : ℝ) : HasDerivAt phase (2/(1+t^2)) t := by
  refine (((Real.hasDerivAt_arctan t).const_mul 2).const_add (Real.pi/2)).congr_deriv ?_
  ring
theorem phase_der_pos (t : ℝ) : 0 < deriv phase t := by rw [(phase_der t).deriv]; positivity
theorem phase_left : phase (-1) = 0 := by rw [phase,Real.arctan_neg,Real.arctan_one]; ring
theorem phase_right : phase 1 = Real.pi := by rw [phase,Real.arctan_one]; ring

private theorem sinp (t : ℝ) : Real.sin (phase t)*(1+t^2) = 1-t^2 := by
  rw [phase,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,
    Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring
private theorem cosp (t : ℝ) : Real.cos (phase t)*(1+t^2) = -2*t := by
  have he : Real.sin (Real.arctan t) = t*Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan,Real.cos_arctan]
    ring
  rw [phase,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,zero_sub,
    Real.sin_two_mul,he]
  have hq := (eq_div_iff (show 1+t^2 ≠ 0 by positivity)).mp (Real.cos_sq_arctan t)
  linear_combination -2*t*hq

private theorem b1 (t : ℝ) : ang.B₁ (phase t)*(1+t^2) = rat.B₁ t := by
  dsimp only [ang,rat]
  linear_combination U0*sinp t+W0*cosp t
private theorem b2 (t : ℝ) : ang.B₂ (phase t)*(1+t^2) = rat.B₂ t := by
  dsimp only [ang,rat]
  linear_combination W0*sinp t-U0*cosp t

theorem C_phase (t : ℝ) : ang.C (phase t) = rat.C t := by
  have hl : rat.L t = ang.L (phase t)*(1+t^2)^2 := by
    unfold Rays.L
    rw [← b1,← b2]
    ring
  rw [Rays.C,Rays.C,hl,ang_J,rat_J,mul_div_mul_right _ _ (by positivity)]

theorem lam_phase (t h : ℝ) : ang.lam (phase t) h = (1+t^2)*rat.lam t h := by
  have hp : 0 < 1+t^2 := by positivity
  have he (v : ℝ) : v/J0 = (1+t^2)^2 * (v/(J0*(1+t^2)^2)) := by
    field_simp [J0_pos.ne']
  rw [Rays.lam,Rays.lam,C_phase,ang_J,rat_J,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]

theorem U_phase (t h : ℝ) : U (phase t) h = rat.U t h := by
  unfold U Rays.U
  rw [lam_phase,← b1]; ring
theorem W_phase (t h : ℝ) : W (phase t) h = rat.W t h := by
  unfold W Rays.W
  rw [lam_phase,← b2]; ring
theorem x_phase (t h : ℝ) : x (phase t) h = rat.x t h := by
  change c*U _ _+e*W _ _ = _
  rw [U_phase,W_phase]; rfl
theorem y_phase (t h : ℝ) : y (phase t) h = rat.y t h := by
  change -e*U _ _+c*W _ _ = _
  rw [U_phase,W_phase]; rfl

theorem U_phase_1 (t : ℝ) (hh : h ∈ band) : d1 U (phase t) h * deriv phase t = d1 rat.U t h := by
  have ha := d1_has ((ang_good.U_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => U (phase s) h) (d1 U (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [U_phase] at hd
  exact hd.deriv.symm

theorem U_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 U (phase t) h = d2 rat.U t h :=
  congrArg (fun f => deriv f h) (funext (U_phase t))

theorem W_phase_1 (t : ℝ) (hh : h ∈ band) : d1 W (phase t) h * deriv phase t = d1 rat.W t h := by
  have ha := d1_has ((ang_good.W_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => W (phase s) h) (d1 W (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [W_phase] at hd
  exact hd.deriv.symm

theorem W_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 W (phase t) h = d2 rat.W t h :=
  congrArg (fun f => deriv f h) (funext (W_phase t))

theorem x_phase_1 (t : ℝ) (hh : h ∈ band) : d1 x (phase t) h * deriv phase t = d1 rat.x t h := by
  have ha := d1_has ((ang_good.x_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => x (phase s) h) (d1 x (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [x_phase] at hd
  exact hd.deriv.symm

theorem x_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 x (phase t) h = d2 rat.x t h :=
  congrArg (fun f => deriv f h) (funext (x_phase t))

theorem y_phase_1 (t : ℝ) (hh : h ∈ band) : d1 y (phase t) h * deriv phase t = d1 rat.y t h := by
  have ha := d1_has ((ang_good.y_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => y (phase s) h) (d1 y (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [y_phase] at hd
  exact hd.deriv.symm

theorem y_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 y (phase t) h = d2 rat.y t h :=
  congrArg (fun f => deriv f h) (funext (y_phase t))

#print axioms U_phase_1
end
end Full77
