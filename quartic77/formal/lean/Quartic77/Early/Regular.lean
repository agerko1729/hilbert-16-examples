import Quartic77.Early.Sizes
import Quartic77.Early.Reduction
import Quartic77.Early.Boxes

/- Adapted from Quartic75.Exterior PERegular, PERegularBounds, PENumerator, PEWallIntegral. -/


/-! # Algebraic removal of the near ellipse pole -/
namespace Early77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Low77.Fractions (sl sr)
set_option autoImplicit false
variable {u : ℝ}

def regular (u : ℝ) :=
  (Low77.Fractions.S u-(Data.g:ℝ)*Chart.m*Q' u)/Q u^2 - sl*Chart.m*Q' u/Q u +
  (sl-sr)/(epX true-u)

def approxWall (F : ℝ) :=
  (∫ t in l F..epX false, regular t) + B (l F)/K (l F) - sl - (Data.g:ℝ)/Ym

private theorem split_der (u : ℝ) : K' u = Contact.a*((epX true-u)-(u-epX false)) := by
  have hv := hasDerivAt_id' u
  have hd := ((hv.sub_const (epX false)).const_mul Contact.a).mul (hv.const_sub (epX true))
  have he : K = fun t => Contact.a*(t-epX false)*(epX true-t) := funext Low77.K_split
  have h := Late77.Wall.kd u
  rw [he] at h
  have hh := h.unique hd
  linarith only [hh]

theorem regular_eq (hq : 0 < Q u) (he : u < epX false) :
    regular u = Late77.corrected sl u := by
  have hl := (sub_neg.mpr he).ne
  have hr := (sub_pos.mpr (he.trans Low77.ep_order)).ne'
  have ha := Contact.a_pos.ne'
  have hk : K u ≠ 0 := by rw [Low77.K_split]; exact mul_ne_zero (mul_ne_zero ha hl) hr
  have hh : R u = Low77.Fractions.N u / (K u * Q u^2) - (Data.g:ℝ)*Chart.m*Q' u/Q u^2 := by
    unfold R Late77.num
    rw [Low77.Fractions.N_eq]
    field_simp [Chart.m_pos.ne']
  rw [regular,Late77.corrected,hh,Low77.Fractions.divided,Low77.Fractions.affine,
    Low77.K_split,split_der]
  field_simp
  ring

end
end Early77

/-! # Size and first derivative of the pole-free density -/
namespace Early77
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
open Low77.Fractions (sl sr y0 y1 y2 y3 y4)
set_option autoImplicit false
variable {u : ℝ}

namespace Sizes

private theorem hsl : |sl| ≤ 1000 := by
  have h := Low77.Fractions.Bound.slF.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hsr : |sr| ≤ 1000 := by
  have h := Low77.Fractions.Bound.srF.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy0 : |y0| ≤ 1000 := by
  have h := Low77.Fractions.Bound.y0F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy1 : |y1| ≤ 1000 := by
  have h := Low77.Fractions.Bound.y1F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy2 : |y2| ≤ 1000 := by
  have h := Low77.Fractions.Bound.y2F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy3 : |y3| ≤ 1000 := by
  have h := Low77.Fractions.Bound.y3F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy4 : |y4| ≤ 1000 := by
  have h := Low77.Fractions.Bound.y4F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem poly_step (hu : u ∈ band) : Step Low77.Fractions.S u 5000 10000 := by
  have h := (idjet hu).step
  have h3 := (Step.const (l:=u) hy3).add (h.mul (Step.const hy4))
  have h2 := (Step.const (l:=u) hy2).add (h.mul h3)
  have h1 := (Step.const (l:=u) hy1).add (h.mul h2)
  exact ((Step.const hy0).add (h.mul h1)).mono (by norm_num) (by norm_num)

private theorem pole_step (hu : u ∈ band) : Step (fun t => (epX true-t)⁻¹) u 1 1 := by
  have hv : 1 ≤ epX true-u := by linarith only [Low77.ep_right.1,hu.2]
  have hp := lt_of_lt_of_le zero_lt_one hv
  have hj : |epX true| ≤ 1 := abs_le.mpr
    ⟨by linarith only [Low77.ep_right.1],by linarith only [Low77.ep_right.2]⟩
  have hi : |(epX true-u)⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hp),← one_div]; exact (div_le_one hp).mpr hv
  exact (((Step.const hj).sub (idjet hu).step).inv hp.ne' hi).mono le_rfl (by norm_num)

theorem regular_step (hu : u ∈ band) : Step regular u (10^9) (10^11) := by
  have hq := (iqjet hu).step
  have hd := qstep hu
  have h1 := ((poly_step hu).sub (hd.scale (prod Late77.WallSize.g_size m_size))).mul hq.sq
  have h2 := (hd.scale (prod hsl m_size)).mul hq
  have h3 := (pole_step hu).scale (Late77.Wall.bs hsl hsr)
  have he : regular = fun t =>
      (Low77.Fractions.S t-(Data.g:ℝ)*Chart.m*Q' t)*((Q t)⁻¹)^2 -
        sl*Chart.m*Q' t*(Q t)⁻¹ + (sl-sr)*(epX true-t)⁻¹ := by
    funext t; simp only [regular,div_eq_mul_inv,inv_pow]
  rw [he]
  exact ((h1.sub h2).add h3).mono (by norm_num) (by norm_num)

end Sizes

theorem regular_bound (hu : u ∈ Sizes.band) : |regular u| ≤ 10^9 := (Sizes.regular_step hu).val
theorem regular_diff (hu : u ∈ Sizes.band) : DifferentiableAt ℝ regular u := (Sizes.regular_step hu).d_at
theorem regular_der_bound (hu : u ∈ Sizes.band) : |deriv regular u| ≤ 10^11 := (Sizes.regular_step hu).first

end
end Early77

/-! # Residuals for the regularized wall density -/
namespace Early77
noncomputable section
open Quartic77.Fixed
open Low77.Fractions (sl sr)
set_option autoImplicit false
variable {x v e : ℝ}

theorem Dreg_lower (hx : x ∈ Sizes.band) : 1/1000 ≤ Dreg x := by
  have hp : 1 ≤ epX true-x := by linarith only [Low77.ep_right.1,hx.2]
  have hq : 1/1000 ≤ Q x^2 := by nlinarith only [(Sizes.Q_both hx).1]
  exact hq.trans (le_mul_of_one_le_right (sq_nonneg _) hp)

theorem regular_formula (hx : x ∈ Sizes.band) : regular x = Nreg x/Dreg x := by
  have hp : epX true-x ≠ 0 := by linarith only [Low77.ep_right.1,hx.2]
  have hq := (Sizes.Qp hx).ne'
  unfold regular Nreg Dreg
  field_simp

theorem regular_residual (hx : x ∈ Sizes.band) (he : |v*Dreg x-Nreg x| ≤ e) :
    |v-regular x| ≤ 1000*e := by
  have hp := Dreg_lower hx
  have hn : 0 < Dreg x := by linarith only [hp]
  have ha : (v-regular x)*Dreg x = v*Dreg x-Nreg x := by
    rw [sub_mul,regular_formula hx,div_mul_cancel₀ _ hn.ne']
  rw [← ha,abs_mul,abs_of_pos hn] at he
  linarith only [he,mul_le_mul_of_nonneg_left hp (abs_nonneg (v-regular x))]

end
end Early77

/-! # The wall integral extends through the nearby ellipse pole -/
namespace Early77
noncomputable section
open Quartic77.Fixed Set Filter MeasureTheory Late77.ArcSize
open Low77.Fractions (sl)
open scoped Topology
set_option autoImplicit false
variable {F u v : ℝ}

namespace Sizes
abbrev interior := Ioo (-94/100:ℝ) (-11/100)
theorem lin (ht : Good F) : l F ∈ interior :=
  ⟨ht.left.1,by linarith only [ht.left.2]⟩
theorem rin (ht : Good F) : r F ∈ interior :=
  ⟨by linarith only [ht.right.1,Low77.ep_left.1],by linarith only [ht.right.2,Low77.ep_left.2]⟩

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

theorem part_jet (hu : u ∈ Sizes.interior) : Jet part u (10^9) (10^9) (10^11) := by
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
  (Early77.part_has (rin ht)).comp F ht.r_der.differentiableAt.hasDerivAt

theorem Good.part_rate_small (ht : Good F) : |-regular (r F)*deriv r F| ≤ 1/10^70 := by
  rw [neg_mul,abs_neg]
  exact (prod (regular_bound (rmem ht)) ht.r_bound).trans (by norm_num)

end
end Early77
