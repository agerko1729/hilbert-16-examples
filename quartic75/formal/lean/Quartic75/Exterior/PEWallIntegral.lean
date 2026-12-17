import Quartic75.Exterior.PEBaseWall
import Quartic75.Exterior.PERegularBounds

/-! # The wall integral extends through the nearby ellipse pole -/
namespace PeakEarly
noncomputable section
open Quartic75 Set Filter MeasureTheory LateChord.ArcSize
open LowChord.Fractions (sl)
open scoped Topology
set_option autoImplicit false
variable {F u v : ℝ}

namespace Sizes
abbrev interior := Ioo (-91/100:ℝ) (-11/100)
theorem lin (ht : Good F) : l F ∈ interior :=
  ⟨ht.left.1,by linarith only [ht.left.2]⟩
theorem rin (ht : Good F) : r F ∈ interior :=
  ⟨by linarith only [ht.right.1,LowChord.ep_left.1],by linarith only [ht.right.2,LowChord.ep_left.2]⟩

theorem contains (hu : u ∈ band) (hv : v ∈ band) : uIcc u v ⊆ band := by
  rcases le_total u v with h|h
  · rw [uIcc_of_le h]; exact Icc_subset_Icc hu.1 hv.2
  · rw [uIcc_of_ge h]; exact Icc_subset_Icc hv.1 hu.2

end Sizes
open Sizes

theorem regular_int (hu : u ∈ band) (hv : v ∈ band) : IntervalIntegrable regular volume u v :=
  ContinuousOn.intervalIntegrable fun _ hs => (regular_diff (contains hu hv hs)).continuousAt.continuousWithinAt

def part (u : ℝ) := ∫ t in u..epX false, regular t

theorem part_bound (hu : u ∈ band) : |part u| ≤ 10^9 * |epX false-u| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f:=regular)
    (fun _ hs => regular_bound (contains hu epmem (uIoc_subset_uIcc hs)))

theorem part_has (hu : u ∈ Sizes.interior) : HasDerivAt part (-regular u) u := by
  have hc : ContinuousOn regular Sizes.interior :=
    fun _ hs => (regular_diff (Ioo_subset_Icc_self hs)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_left (regular_int (Ioo_subset_Icc_self hu) epmem)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hu) (regular_diff (Ioo_subset_Icc_self hu)).continuousAt

theorem part_jet (hu : u ∈ Sizes.interior) : Jet part u (10^9) (10^9) (10^9) := by
  have hv := Ioo_subset_Icc_self hu
  have hd : |epX false-u| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [epmem.1,hv.2],by linarith only [epmem.2,hv.1]⟩
  have hm : ∀ᶠ z in 𝓝 u, z ∈ Sizes.interior := isOpen_Ioo.mem_nhds hu
  exact ⟨(part_bound hv).trans (mul_le_of_le_one_right (by positivity) hd),_,
    (regular_step hv).neg,hm.mono fun _ ht => part_has ht⟩

theorem Good.wall_regular (ht : Good F) :
    wall F = approxWall F + sl + (Data.g:ℝ)/Ym - part (r F) := by
  have he : (∫ t in l F..r F, regular t) = ∫ t in l F..r F, R t := by
    rw [← ht.corrected_eq sl]
    apply intervalIntegral.integral_congr
    intro t hh
    have hp := ht.wall_pos hh
    rw [uIcc_of_le ht.contacts.order.le] at hh
    exact regular_eq hp.1 (hh.2.trans_lt ht.right.2)
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (regular_int (lmem ht) (rmem ht)) (regular_int (rmem ht) epmem)
  unfold wall approxWall part
  linarith only [he,hh]

theorem Good.part_small (ht : Good F) : |part (r F)| ≤ 1/10^75 := by
  have hb := part_bound (rmem ht)
  rw [abs_of_pos (sub_pos.mpr ht.right.2)] at hb
  linarith only [hb,ht.right.1]

theorem Good.part_has (ht : Good F) :
    HasDerivAt (fun t => part (r t)) (-regular (r F)*deriv r F) F :=
  (PeakEarly.part_has (rin ht)).comp F ht.r_der.differentiableAt.hasDerivAt

theorem Good.part_rate_small (ht : Good F) : |-regular (r F)*deriv r F| ≤ 1/10^70 := by
  rw [neg_mul,abs_neg]
  exact (prod (regular_bound (rmem ht)) ht.r_bound).trans (by norm_num)

end
end PeakEarly
