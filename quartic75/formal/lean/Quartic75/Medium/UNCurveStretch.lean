import Quartic75.Medium.LNCurveStretch

/-! # Comparison along two upper radial lines -/
namespace Mid75.Upper
noncomputable section
set_option autoImplicit false

namespace CurveStretch
private theorem line {u r : ℝ} (hu : |u| ≤ 1) (hr : |r| ≤ 6) :
    |63/100+r*u| ≤ 19 := by
  have h : |r*u| ≤ 6 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg r) hu).trans hr
  linarith only [h,abs_add_le (63/100:ℝ) (r*u),show |(63/100:ℝ)| ≤ 1 by norm_num]

private theorem distance {u x y : ℝ} (hu : |u| ≤ 1) (hxy : |x-y| ≤ 10^160*tiny) :
    |(63/100+x*u)-(63/100+y*u)| ≤ 10^160*tiny := by
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hxy

private theorem rescale {e C x y u : ℝ} (hu : |u| ≤ 1) (h : PairBound e C x y) :
    PairBound e C (x*u) (y*u) := by
  have hh (w : ℝ) : |w*u| ≤ |w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  exact ⟨(hh x).trans h.left,(hh y).trans h.right,by rw [← sub_mul]; exact (hh _).trans h.close⟩

private theorem shifted {e C x y u : ℝ} {f : FN₁} (hu : |u| ≤ 1)
    (h : Twin e C f (63/100+x*u) (63/100+y*u)) :
    Twin e C (fun b r => f b (63/100+r*u)) x y := by
  have hd (z : ℝ) : HasDerivAt (fun r : ℝ => 63/100+r*u) u z := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id z).mul_const u).const_add (63/100)
  exact Twin.of_der (h.left.hasDerivAt.comp (h := fun r : ℝ => 63/100+r*u) x (hd x))
    (h.right.hasDerivAt.comp (h := fun r : ℝ => 63/100+r*u) y (hd y)) h.val (rescale hu h.der)
end CurveStretch

open CurveStretch

theorem coord_shift_twin {u x y : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (hxy : |x-y| ≤ 10^160*tiny) :
    Twin (10^180*tiny) (10^2) (fun _ r => 63/100+r*u) x y := by
  refine shifted (f := fun _ z => z) hu ?_
  simpa only [mul_one] using coord_twin (u := 1) (by norm_num)
    (line hu hx) (line hu hy) (distance hu hxy)

theorem stretch_shift_twin {u x y : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (hxy : |x-y| ≤ 10^160*tiny) :
    Twin (10^180*tiny) (10^4) (fun b r => stretch b (63/100+r*u)) x y := by
  refine shifted (f := stretch) hu ?_
  simpa only [mul_one] using stretch_twin (u := 1) (by norm_num)
    (line hu hx) (line hu hy) (distance hu hxy)

theorem stretchD_shift_twin {u x y : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (hxy : |x-y| ≤ 10^160*tiny) :
    Twin (10^180*tiny) (10^4) (fun b r => deriv (stretch b) (63/100+r*u)) x y := by
  refine shifted (f := fun b => deriv (stretch b)) hu ?_
  simpa only [mul_one] using stretchD_twin (u := 1) (by norm_num)
    (line hu hx) (line hu hy) (distance hu hxy)

end
end Mid75.Upper
