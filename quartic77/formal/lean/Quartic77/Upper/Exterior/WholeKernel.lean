import Quartic77.Upper.Exterior.WholeSign

/-!
# Comparison of absolute heights on a whole oval

The kernel vanishes below its height. Raising the height amounts
to multiplying the kernel by a nondecreasing function of B. The
matched derivative integrates to zero at every height. Consequently
the resulting sign comparison needs no change of variables across
the maximum and no estimates on improper integrals.
-/
namespace Peak77.Whole
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {h k v x : ℝ}

def ker (h v : ℝ) := Real.sqrt (1-h/max h v)
def raw (h x : ℝ) := x^2787*coeff x*ker h (B x)
def period (h : ℝ) := ∫ x in (0:ℝ)..A, raw h x

theorem ker_cont (hh : 0 < h) : Continuous (ker h) := by
  exact (continuous_const.sub (continuous_const.div (continuous_const.max continuous_id)
    (fun x => (hh.trans_le (le_max_left h x)).ne'))).sqrt

theorem ker_zero (hh : 0 < h) (hv : v ≤ h) : ker h v = 0 := by
  simp [ker,max_eq_left hv,hh.ne']

theorem ker_nn (h v : ℝ) : 0 ≤ ker h v := Real.sqrt_nonneg _

theorem ker_le (hh : 0 < h) (v : ℝ) : ker h v ≤ 1 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · linarith only [div_nonneg hh.le (hh.le.trans (le_max_left h v))]

theorem ker_mono (hh : 0 < h) : Monotone (ker h) := by
  intro a b hab
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left (div_le_div_of_nonneg_left hh.le (hh.trans_le (le_max_left h a))
    (max_le_max_left h hab)) _

theorem ker_stack (hh : 0 < h) (hk : h < k) (v : ℝ) :
    ker k v = ker h v * ker (k-h) (v-h) := by
  rcases le_or_gt v k with hv|hv
  · rw [ker_zero (hh.trans hk) hv,ker_zero (sub_pos.mpr hk) (sub_le_sub_right hv h),mul_zero]
  have hp := (hh.trans hk).trans hv
  have hq := hk.trans hv
  unfold ker
  rw [max_eq_right hv.le,max_eq_right hq.le,max_eq_right (sub_le_sub_right hv.le h)]
  rw [←Real.sqrt_mul (sub_nonneg.mpr ((div_le_one hp).mpr hq.le))]
  congr 1
  field_simp [hp.ne',(sub_pos.mpr hq).ne']
  ring

theorem raw_cont (hh : 0 < h) : Continuous (raw h) :=
  ((continuous_id.pow _).mul coeff_cont).mul ((ker_cont hh).comp B_cont)

private theorem null (hh : 0 < h) : (∫ x in (0:ℝ)..A, slope x*ker h (B x)) = 0 := by
  have ht := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=A) (fun x _ => B_der x)
    (continuous_const.mul slope_cont).continuousOn (ker_cont hh)
  have he : B 0 = B A := by simp [B]
  rw [he,intervalIntegral.integral_same] at ht
  have hi : 2790*(∫ x in (0:ℝ)..A, slope x*ker h (B x)) = 0 := by
    rw [←intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ ht
    apply intervalIntegral.integral_congr
    intro x _
    change 2790*(slope x*ker h (B x)) = ker h (B x)*(2790*slope x)
    ring
  linarith only [hi]

namespace Pair
variable (p : Pair)
def weighted (h x : ℝ) := p.density x*ker h (B x)
def ratio (h k : ℝ) := ker (k-h) (p.V-h)
def gain (h k x : ℝ) := p.ratio h k*p.weighted h x-p.weighted k x

theorem weighted_cont (hh : 0 < h) : Continuous (p.weighted h) :=
  p.density_cont.mul ((ker_cont hh).comp B_cont)

theorem weighted_eq (hh : 0 < h) : (∫ x in (0:ℝ)..A, p.weighted h x) = period h := by
  have h₁ : IntervalIntegrable (raw h) volume 0 A := (raw_cont hh).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => slope x*ker h (B x)) volume 0 A :=
    (slope_cont.mul ((ker_cont hh).comp B_cont)).intervalIntegrable _ _
  calc
    _ = (∫ x in (0:ℝ)..A, raw h x - p.rate*(slope x*ker h (B x))) := by
      apply intervalIntegral.integral_congr
      intro x _
      unfold weighted density adjusted raw slope
      ring
    _ = period h := by rw [intervalIntegral.integral_sub h₁ (h₂.const_mul _),
      intervalIntegral.integral_const_mul,null hh,mul_zero,sub_zero]; rfl

theorem ratio_nn (h k : ℝ) : 0 ≤ p.ratio h k := ker_nn _ _
theorem ratio_le (hk : h < k) : p.ratio h k ≤ 1 := ker_le (sub_pos.mpr hk) _

theorem gain_cont (hh : 0 < h) (hk : h < k) : Continuous (p.gain h k) :=
  (continuous_const.mul (p.weighted_cont hh)).sub (p.weighted_cont (hh.trans hk))

theorem gain_eq (hh : 0 < h) (hk : h < k) :
    (∫ x in (0:ℝ)..A, p.gain h k x) = p.ratio h k * period h-period k := by
  have h₁ : IntervalIntegrable (p.weighted h) volume 0 A := (p.weighted_cont hh).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (p.weighted k) volume 0 A :=
    (p.weighted_cont (hh.trans hk)).intervalIntegrable _ _
  unfold gain
  rw [intervalIntegral.integral_sub (h₁.const_mul _) h₂, intervalIntegral.integral_const_mul,
    p.weighted_eq hh,p.weighted_eq (hh.trans hk)]

theorem gain_nn (hh : 0 < h) (hk : h < k) (hx : x ∈ Icc 0 A) : 0 ≤ p.gain h k x := by
  have he : p.gain h k x = ker h (B x)*(p.density x*(p.ratio h k-ker (k-h) (B x-h))) := by
    unfold gain weighted
    rw [ker_stack hh hk]
    ring
  rw [he]
  apply mul_nonneg (ker_nn _ _)
  rcases p.sign hx with hm|hm
  · exact mul_nonneg hm.2 (sub_nonneg.mpr (ker_mono (sub_pos.mpr hk) (sub_le_sub_right hm.1 h)))
  · exact mul_nonneg_of_nonpos_of_nonpos hm.2
      (sub_nonpos.mpr (ker_mono (sub_pos.mpr hk) (sub_le_sub_right hm.1 h)))

theorem compare (hh : 0 < h) (hk : h < k) : period k ≤ p.ratio h k*period h := by
  rw [←sub_nonneg,←p.gain_eq hh hk]
  exact intervalIntegral.integral_nonneg Apos.le (fun _ hx => p.gain_nn hh hk hx)
end Pair

theorem lower (hh : 0 < h) (hk : h ≤ k) (ht : 0 < period k) : period k ≤ period h := by
  obtain ⟨p⟩ := pair_exists
  rcases hk.eq_or_lt with rfl|hk
  · exact le_rfl
  have hc := p.compare hh hk
  have hp := pos_of_mul_pos_right (ht.trans_le hc) (p.ratio_nn h k)
  exact hc.trans (mul_le_of_le_one_left hp.le (p.ratio_le hk))

end
end Peak77.Whole
