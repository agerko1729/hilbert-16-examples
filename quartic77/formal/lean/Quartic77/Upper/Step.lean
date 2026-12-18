import Quartic77.Upper.Loop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A continuously differentiable step and its compactly supported derivative. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Step
open MeasureTheory
variable {r a t : ℝ}

def tent (t : ℝ) := max (1-|t|) 0
def base (t : ℝ) := ∫ x in (-1:ℝ)..t, tent x
def jump (r a t : ℝ) := base ((t-a)/r)/base 1
def bump (r a t : ℝ) := tent ((t-a)/r)/r/base 1

theorem nonneg (t : ℝ) : 0 ≤ tent t := le_max_right _ _
theorem zero (h : 1 ≤ |t|) : tent t = 0 := max_eq_right (sub_nonpos.mpr h)
theorem ct : Continuous tent := by unfold tent;fun_prop
theorem db (t : ℝ) : HasDerivAt base (tent t) t :=
  intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable _ _)
    ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
theorem norm_pos : 0 < base 1 := by
  apply intervalIntegral.integral_pos (by norm_num) ct.continuousOn (fun x _ => nonneg x)
  exact ⟨0,by norm_num,by norm_num [tent]⟩
theorem below (h : t ≤ -1) : base t = 0 := by
  unfold base
  have hi : EqOn tent (fun _ => 0) (uIcc (-1:ℝ) t) := by
    rw [uIcc_of_ge h]
    intro y hy
    apply zero
    linarith only [hy.2,neg_le_abs y]
  rw [intervalIntegral.integral_congr hi, intervalIntegral.integral_zero]
theorem above (h : 1 ≤ t) : base t = base 1 := by
  have hi : EqOn tent (fun _ => 0) (uIcc (1:ℝ) t) := by
    rw [uIcc_of_le h]
    exact fun y hy => zero (hy.1.trans (le_abs_self y))
  unfold base
  rw [←intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable (-1) 1)
    (ct.intervalIntegrable 1 t),intervalIntegral.integral_congr hi,intervalIntegral.integral_zero,add_zero]
theorem base_mono : Monotone base :=
  monotone_of_deriv_nonneg (fun t => (db t).differentiableAt) (fun t => (db t).deriv.symm ▸ nonneg t)
theorem bd (r a t : ℝ) : HasDerivAt (jump r a) (bump r a t) t := by
  have h := ((hasDerivAt_id t).sub_const a).div_const r
  apply (((db _).comp t h).div_const (base 1)).congr_deriv
  simp [bump,div_eq_mul_inv]

theorem jump_c (r a : ℝ) : Continuous (jump r a) :=
  continuous_iff_continuousAt.mpr (fun t => (bd r a t).continuousAt)
theorem bump_c (r a : ℝ) : Continuous (bump r a) := by unfold bump tent;fun_prop

theorem bump_nn (hr : 0 < r) (a t : ℝ) : 0 ≤ bump r a t :=
  div_nonneg (div_nonneg (nonneg _) hr.le) norm_pos.le
theorem bump_here (hr : 0 < r) (a : ℝ) : 0 < bump r a a := by
  apply div_pos (div_pos _ hr) norm_pos
  norm_num [tent]
theorem bump_far (hr : 0 < r) (h : r ≤ |t-a|) : bump r a t = 0 := by
  have he : 1 ≤ |(t-a)/r| := by rw [abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul];exact h
  rw [bump,zero he,zero_div,zero_div]
theorem jump_left (hr : 0 < r) (h : t ≤ a-r) : jump r a t = 0 := by
  have he : (t-a)/r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith only [h])
  rw [jump,below he,zero_div]
theorem jump_right (hr : 0 < r) (h : a+r ≤ t) : jump r a t = 1 := by
  have he : 1 ≤ (t-a)/r := (le_div_iff₀ hr).mpr (by linarith only [h])
  rw [jump,above he,div_self norm_pos.ne']
theorem jump_compare (hr : 0 < r) {b : ℝ} (h : a ≤ b) (t : ℝ) : jump r b t ≤ jump r a t :=
  div_le_div_of_nonneg_right (base_mono (div_le_div_of_nonneg_right (sub_le_sub_left h t) hr.le)) norm_pos.le

theorem same {s b : ℝ} (hr : 0 < r) (hs : 0 < s) (h : |b-a|+s ≤ r)
    (ht : r ≤ |t-a|) : jump r a t = jump s b t := by
  have p := le_abs_self (b-a)
  have q := neg_le_abs (b-a)
  rcases le_total a t with hi|hi
  · rw [abs_of_nonneg (sub_nonneg.mpr hi)] at ht
    rw [jump_right hr (by linarith),jump_right hs (by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at ht
    rw [jump_left hr (by linarith),jump_left hs (by linarith)]
end Step

end
end Quartic77.Upper
