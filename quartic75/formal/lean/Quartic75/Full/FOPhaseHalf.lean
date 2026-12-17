import Quartic75.Full.FODeriv

namespace Full75
open Function Filter
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

private theorem ah1 (t : ℝ) : ang.B₁ (t+Real.pi) = -ang.B₁ t := by
  dsimp only [ang]
  rw [Real.sin_add_pi,Real.cos_add_pi]
  ring
private theorem ah2 (t : ℝ) : ang.B₂ (t+Real.pi) = -ang.B₂ t := by
  dsimp only [ang]
  rw [Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem lam_half (t h : ℝ) : ang.lam (t+Real.pi) h = ang.lam t h := by
  simp only [Rays.lam,Rays.C,Rays.J,Rays.L,ah1,ah2,neg_sq]

theorem U_half (t h : ℝ) : U (t+Real.pi) h = -U t h := by
  unfold U Rays.U
  rw [lam_half,ah1,mul_neg]
theorem W_half (t h : ℝ) : W (t+Real.pi) h = -W t h := by
  unfold W Rays.W
  rw [lam_half,ah2,mul_neg]
theorem x_half (t h : ℝ) : x (t+Real.pi) h = -x t h := by
  change c*U _ _+e*W _ _ = -(c*U _ _+e*W _ _)
  rw [U_half,W_half]
  ring
theorem y_half (t h : ℝ) : y (t+Real.pi) h = -y t h := by
  change (-e)*U _ _+c*W _ _ = -((-e)*U _ _+c*W _ _)
  rw [U_half,W_half]
  ring

theorem U_half_1 (t : ℝ) (hh : h ∈ band) : d1 U (t+Real.pi) h = -d1 U t h := by
  have ha (s : ℝ) := d1_has ((ang_good.U_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => U (s+Real.pi) h) (d1 U (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [U_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem U_half_2 (t : ℝ) (hh : h ∈ band) : d2 U (t+Real.pi) h = -d2 U t h := by
  have ha := d2_has ((ang_good.U_smooth t hh).differentiableAt (by norm_num))
  change deriv (U (t+Real.pi)) h = _
  rw [show U (t+Real.pi) = -(U t) from funext (U_half t)]
  exact ha.neg.deriv

theorem W_half_1 (t : ℝ) (hh : h ∈ band) : d1 W (t+Real.pi) h = -d1 W t h := by
  have ha (s : ℝ) := d1_has ((ang_good.W_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => W (s+Real.pi) h) (d1 W (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [W_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem W_half_2 (t : ℝ) (hh : h ∈ band) : d2 W (t+Real.pi) h = -d2 W t h := by
  have ha := d2_has ((ang_good.W_smooth t hh).differentiableAt (by norm_num))
  change deriv (W (t+Real.pi)) h = _
  rw [show W (t+Real.pi) = -(W t) from funext (W_half t)]
  exact ha.neg.deriv

theorem x_half_1 (t : ℝ) (hh : h ∈ band) : d1 x (t+Real.pi) h = -d1 x t h := by
  have ha (s : ℝ) := d1_has ((ang_good.x_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => x (s+Real.pi) h) (d1 x (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [x_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem x_half_2 (t : ℝ) (hh : h ∈ band) : d2 x (t+Real.pi) h = -d2 x t h := by
  have ha := d2_has ((ang_good.x_smooth t hh).differentiableAt (by norm_num))
  change deriv (x (t+Real.pi)) h = _
  rw [show x (t+Real.pi) = -(x t) from funext (x_half t)]
  exact ha.neg.deriv

theorem y_half_1 (t : ℝ) (hh : h ∈ band) : d1 y (t+Real.pi) h = -d1 y t h := by
  have ha (s : ℝ) := d1_has ((ang_good.y_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => y (s+Real.pi) h) (d1 y (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [y_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem y_half_2 (t : ℝ) (hh : h ∈ band) : d2 y (t+Real.pi) h = -d2 y t h := by
  have ha := d2_has ((ang_good.y_smooth t hh).differentiableAt (by norm_num))
  change deriv (y (t+Real.pi)) h = _
  rw [show y (t+Real.pi) = -(y t) from funext (y_half t)]
  exact ha.neg.deriv
end
end Full75
