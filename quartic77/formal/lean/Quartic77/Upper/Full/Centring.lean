import Quartic77.Upper.Full.Gauge
import Quartic77.Upper.Full.Samples
import Quartic77.Upper.Full.Integral

/-! Recenter the rounded radius, with an error vanishing at the contact. -/
namespace Full77.Upper
open CertReal Set Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 8192

abbrev mid := Tab3.box.real
def lift (j w : ℝ) := mid.lam j w + (1-mid.lam 0 0)

theorem lift_origin : lift 0 0 = 1 := by unfold lift;ring
theorem lift_shift (j w : ℝ) : |lift j w-mid.lam j w| ≤ tol := by
  rw [lift,add_sub_cancel_left,abs_sub_comm]
  exact Tab3.anchor.zero

theorem mid_i : mid.i = 7/64 := by
  change ((14:ℤ)/128-(-14:ℤ)/128)/2 = (7/64:ℝ)
  norm_num

theorem mid_t (j : ℝ) : mid.t j = mid.i*j := by
  have he : mid.t 0 = 0 := Tab3.anchor.ray
  unfold Box.t at he ⊢
  linarith only [he]

variable {j w : ℝ}

private theorem actual_zero : trueLam mid 0 0 = 1 := by
  have h : (0:ℝ)∈wide := by norm_num [wide]
  have a := true_safe (by norm_num [span] : (0:ℝ)∈span) (H_band h)
  have b := proposed_safe (t:=0) (v:=1) (by norm_num [span]) (by norm_num)
  have e : |lam 0 0-1| ≤ 25*|potential 0 (lam 0 0)-potential 0 1| := (a.dist b).2.2
  rw [potential_true _ (H_band h),potential_zero,H,mul_zero,add_zero,sub_self,abs_zero,mul_zero] at e
  rw [trueLam,Tab3.anchor.ray]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

private theorem center_diff (hw : w∈wide) :
    DifferentiableAt ℝ (fun z => mid.lam 0 z-trueLam mid 0 z) w :=
  (diffW ((checked hw).panel _ three_mem).lam_smooth).sub
    (diffH ((rat_good.lam_smooth _ (H_band hw)).of_le (by norm_num)))

private theorem center_slope (hw : w∈wide) :
    |deriv (fun z => mid.lam 0 z-trueLam mid 0 z) w| ≤ 1/10^550 := by
  have hm := Tab3.tests.valid Tab3.sized Tab.bound
  have hb := Tab3.anchor.energy hm hw
  have ha := Tab3.anchor.node
  let t := mid.t 0
  let v := trueLam mid 0 w
  let u := mid.lam 0 w
  have hD : DifferentiableAt ℝ (trueLam mid 0) w :=
    diffH ((rat_good.lam_smooth t (H_band hw)).of_le (by norm_num))
  have hs : SafeAt t v := true_safe (hm.order.t_mem ha) (H_band hw)
  have hu : SafeAt t u := hm.safe ha hw
  have he : (fun z => potential t (trueLam mid 0 z)) =ᶠ[nhds w] (fun z => Chart.T+H z) := by
    filter_upwards [(H_der w).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (H_band hw))]
      with z hz
    exact potential_true t hz
  have hz : HasDerivAt (potential t) (-radial t v) (trueLam mid 0 w) := hs.val_der
  have h₁ : -radial t v*deriv (trueLam mid 0) w = 4*a^2 :=
    (hz.comp w hD.hasDerivAt).unique (((H_der w).const_add Chart.T).congr_of_eventuallyEq he)
  have h₂ : |-radial t u*deriv (mid.lam 0) w-4*a^2| ≤ 5*tol := by
    have e : |d2 mid.energyErr 0 w| ≤ 5*tol := hb.der
    rwa [hm.energy_w ha hw] at e
  have h₃ : |radial t u-radial t v| ≤ 20*(10^6*tol) :=
    (hu.dist hs).2.1.trans (mul_le_mul_of_nonneg_left ((checked hw).radius three_mem ha) (by norm_num))
  have h₄ : |deriv (mid.lam 0) w| ≤ 1 := (hm.lw_size _ ha _ hw).trans (by norm_num)
  let y := deriv (mid.lam 0) w-deriv (trueLam mid 0) w
  have h₅ : |radial t v*y| ≤ 5*tol + 20*(10^6*tol)*1 := by
    rw [show radial t v*y = -((-radial t u*deriv (mid.lam 0) w-4*a^2)+
      (radial t u-radial t v)*deriv (mid.lam 0) w) by unfold y; rw [←h₁];ring,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add h₂ (ArcSize.prod h₃ h₄))
  rw [abs_mul,abs_of_pos (show 0 < radial t v from hs.speed_pos),tol] at h₅
  have h₆ : 1/25 ≤ radial t v := hs.speed_bounds.1
  have hd : DifferentiableAt ℝ (mid.lam 0) w := diffW hm.lam_smooth
  rw [deriv_fun_sub hd hD]
  change |y| ≤ _
  linarith only [h₅,mul_le_mul_of_nonneg_right h₆ (abs_nonneg y)]

private theorem center_error (hw : w∈wide) : |lift 0 w-trueLam mid 0 w| ≤ (1/10^550)*w := by
  have h : |(mid.lam 0 w-trueLam mid 0 w)-(mid.lam 0 0-trueLam mid 0 0)| ≤
      (1/10^550)*|w-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun _ hx => center_diff hx)
      (fun _ hx => center_slope hx) (convex_Icc _ _) (by norm_num [wide]) hw
  rw [actual_zero,sub_zero,abs_of_nonneg hw.1] at h
  unfold lift
  convert h using 1
  congr 1;ring

theorem lift_error (hj : j∈span) (hw : w∈wide) :
    |lift j w-trueLam mid j w| ≤ (1/10^545)*(|j|+w) := by
  have hg := checked hw
  have hm := hg.panel mid three_mem
  let f := fun t => mid.lam t w-trueLam mid t w
  have he (t : ℝ) : HasDerivAt f (d1 mid.lam t w-trueLd mid t w) t := by
    have hv := d1_has (hm.lam_smooth.contDiffAt (x:=(t,w)) |>.differentiableAt (by norm_num))
    have hl := d1_has ((rat_good.lam_smooth (mid.t t) hg.within).differentiableAt (by norm_num))
    exact (hv.sub (hl.comp t (mid.t_der t))).congr_deriv (by unfold trueLd;ring)
  have hs (t : ℝ) (ht : t∈span) : |deriv f t| ≤ 10^15*tol := by
    rw [(he t).deriv];exact hg.slope three_mem ht
  have ha : |f j-f 0| ≤ (10^15*tol)*|j-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (he t).differentiableAt)
      hs (convex_Icc _ _) (by norm_num [span]) hj
  have hd : lift j w-trueLam mid j w=(f j-f 0)+(lift 0 w-trueLam mid 0 w) := by
    unfold f lift
    ring
  rw [hd]
  refine ((abs_add_le _ _).trans (add_le_add ha (center_error hw))).trans ?_
  rw [sub_zero,tol]
  linarith only [hw.1]

end
end Full77.Upper
