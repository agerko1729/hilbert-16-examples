import Quartic75.Exterior.EAScalarVariation

/-!
# Scalar displacement and derivative estimates

The fundamental theorem of calculus gives the exact displacement divided
by the fixed rate. The variational formula controls its derivative with
a quadratic remainder from the exponential. Both estimates compare with
the nominal integral at the original launch height.
-/

namespace Annular75.Scalar

open Function Set Filter MeasureTheory
open Center75 (rho rho_pos rho_small)
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {j : Bool} {H : Bool → ℝ → ℝ → ℝ} {h s : ℝ}

def nominalRate (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) :=
  ∫ t in 0..2*Real.pi, d2 (H false) t h

lemma flat_cont (A : Bounds j H) (hh : h ∈ (strip j)) : Continuous (fun t => H false t h) :=
  continuous_iff_continuousAt.mpr (fun t => (A.smooth false t h hh).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

lemma flat_partial (A : Bounds j H) (hh : h ∈ (strip j)) : Continuous (fun t => d2 (H false) t h) :=
  continuous_iff_continuousAt.mpr (fun t => (partial_continuous A false t hh).comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

theorem nominal_deriv (A : Bounds j H) (hh : h ∈ (launch j)) :
    HasDerivAt (nominal H) (nominalRate H h) h := by
  have hh' := launch_subset hh
  have hn : (strip j) ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh'
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => H false t x) (F' := fun x t => d2 (H false) t x)
    (bound := fun _ => M) hn ?_ ((flat_cont A hh').intervalIntegrable _ _)
    (flat_partial A hh').aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with x hx
    exact (flat_cont A hx).aestronglyMeasurable
  · exact Eventually.of_forall (fun t _ x hx => A.slope false t x hx)
  · exact Eventually.of_forall (fun t _ x hx => (vertical A false t hx).differentiableAt.hasDerivAt)

lemma nominalRate_cont (A : Bounds j H) (hh : h ∈ (launch j)) : ContinuousAt (nominalRate H) h := by
  have hh' := launch_subset hh
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact (flat_partial A hk).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact Eventually.of_forall (fun t _ => A.slope false t k hk)
  · exact Eventually.of_forall (fun t _ => (partial_continuous A false t hh').comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl)

theorem nominal_smooth (A : Bounds j H) (hh : h ∈ (launch j)) : ContDiffAt ℝ 1 (nominal H) h :=
  smooth_of_deriv hh (fun _ hx => nominal_deriv A hx) (fun _ hx => nominalRate_cont A hx)

theorem disp_smooth (A : Bounds j H) (hh : h ∈ (launch j)) : ContDiffAt ℝ 1 (disp H) h :=
  ((ret_smooth A hh).sub contDiffAt_id).div_const rho

theorem disp_deriv (A : Bounds j H) (hh : h ∈ (launch j)) :
    HasDerivAt (disp H) ((Real.exp (rho * pathRate H h (2*Real.pi)) - 1)/rho) h :=
  ((ret_deriv A hh).sub (hasDerivAt_id' h)).div_const rho

theorem disp_integral (A : Bounds j H) (hh : h ∈ (launch j)) :
    disp H h = ∫ s in 0..2*Real.pi, H true s (flow H h s) := by
  have hf : ContinuousOn (fun t => rho * H true t (flow H h t)) times :=
    fun t ht => (continuousAt_const.mul (along A hh ht)).continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ode A hh (time_segment end_time ht))
    (hf.mono (time_segment end_time)).intervalIntegrable
  rw [initial A hh, intervalIntegral.integral_const_mul] at hd
  unfold disp ret
  rw [← hd, mul_div_cancel_left₀ _ rho_pos.ne']

private def cutoff : ℝ := 1/G^50

private lemma budget : 72*cutoff < 1/G^40 := by
  have h : (72:ℝ) < G^10 := by
    calc
      _ < (10:ℝ)^2 := by norm_num
      _ ≤ G := G_ge _ (by decide)
      _ ≤ G^10 := by simpa only [pow_one] using G_mono (by decide : 1 ≤ 10)
  rw [cutoff,mul_one_div,div_lt_div_iff₀ (pow_pos G_pos _) (pow_pos G_pos _),
    one_mul,show 50 = 10+40 by rfl,pow_add]
  exact mul_lt_mul_of_pos_right h (pow_pos G_pos _)

private lemma deviation {u v : ℝ → ℝ} (hu : ContinuousOn u times) (hv : Continuous v)
    (he : ∀ t ∈ times, |u t - v t| ≤ cutoff) :
    |(∫ t in 0..2*Real.pi, u t) - (∫ t in 0..2*Real.pi, v t)| ≤ cutoff*8 := by
  rw [← intervalIntegral.integral_sub (hu.mono (time_segment end_time)).intervalIntegrable
      (hv.intervalIntegrable _ _)]
  exact integral_bound end_time he

theorem value_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |disp H h - nominal H h| < 1/G^40 := by
  rw [disp_integral A hh, nominal]
  refine (deviation (fun t ht => (along A hh ht).continuousWithinAt)
    (flat_cont A (launch_subset hh)) (fun t ht =>
      A.close t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht))).trans_lt ?_
  have hc : 0 < cutoff := one_div_pos.mpr (pow_pos G_pos _)
  exact (show cutoff*8 ≤ 72*cutoff by linarith only [hc]).trans_lt budget

private lemma exponential_error {x : ℝ} (hx : |x| ≤ M*8) :
    |(Real.exp (rho*x)-1)/rho - x| ≤ 64*cutoff := by
  have he : (Real.exp (rho*x)-1)/rho - x = (Real.exp (rho*x)-1-rho*x)/rho := by
    field_simp [rho_pos.ne']
  have hr : |(Real.exp (rho*x)-1)/rho - x| ≤ rho*x^2 := by
    rw [he,abs_div,abs_of_pos rho_pos,div_le_iff₀ rho_pos]
    exact (Real.abs_exp_sub_one_sub_id_le (small_rate hx)).trans_eq (by ring)
  have hs : x^2 ≤ (M*8)^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have ht : tiny^2 ≤ cutoff :=
    (show tiny^2 ≤ tiny by nlinarith only [tiny_pos,tiny_small]).trans
      (one_div_le_one_div_of_le (pow_pos G_pos 50) (G_mono (by decide : 50 ≤ 240)))
  calc
    _ ≤ rho*x^2 := hr
    _ ≤ tiny^4*(M*8)^2 := mul_le_mul rho_four hs (sq_nonneg _) (pow_nonneg tiny_pos.le _)
    _ = 64*tiny^2*(tiny*M)^2 := by ring
    _ ≤ 64*tiny^2 := mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg tiny))
      (pow_le_one₀ (mul_nonneg tiny_pos.le M_pos.le) tiny_M)
    _ ≤ 64*cutoff := mul_le_mul_of_nonneg_left ht (by norm_num)

theorem slope_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| < 1/G^40 := by
  rw [(disp_deriv A hh).deriv,(nominal_deriv A hh).deriv]
  let J := pathRate H h (2*Real.pi)
  have hj : |J| ≤ M*8 := integral_bound end_time (fun t ht => A.slope true t _ (mem A hh ht))
  have hd : |J - nominalRate H h| ≤ cutoff*8 :=
    deviation (fun t ht => (along_partial A hh ht).continuousWithinAt)
      (flat_partial A (launch_subset hh)) (fun t ht =>
        A.closeSlope t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht))
  calc
    _ ≤ |(Real.exp (rho*J)-1)/rho - J| + |J-nominalRate H h| := abs_sub_le _ _ _
    _ ≤ 64*cutoff + cutoff*8 := add_le_add (exponential_error hj) hd
    _ = 72*cutoff := by ring
    _ < _ := budget

theorem deriv_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| < 1/G^40 :=
  slope_error A hh

private lemma coarser : 1/G^40 ≤ 1/G :=
  one_div_le_one_div_of_le G_pos (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))

theorem value_error_le (A : Bounds j H) (hh : h ∈ (launch j)) :
    |disp H h - nominal H h| ≤ 1/G :=
  (value_error A hh).le.trans coarser

theorem slope_error_le (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| ≤ 1/G :=
  (slope_error A hh).le.trans coarser

end
end Annular75.Scalar
