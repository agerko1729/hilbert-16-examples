import Quartic75.Flow.LMPolarDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Radial growth on a band of values

If all crossings of a level are upwards, the function cannot drop from
above that level to below it. Consequently a segment with both endpoints
in the open band stays there, and the slope bound holds throughout.
-/
namespace Cap75.Upper.Polar
noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false

private theorem noDown {f : ℝ → ℝ} {x y q : ℝ}
    (hc : Continuous f) (hxy : x ≤ y) (hx : q < f x) (hy : f y < q)
    (hd : ∀ z ∈ Icc x y, f z = q → 0 < deriv f z) : False := by
  have K : IsCompact (Icc x y ∩ {z | f z = q}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have N : (Icc x y ∩ {z | f z = q}).Nonempty := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hxy hc.continuousOn ⟨hy.le,hx.le⟩
    exact ⟨z,hz,he⟩
  obtain ⟨z,⟨hz,he⟩,hm⟩ := K.exists_isGreatest N
  change f z = q at he
  have hzy : z < y := lt_of_le_of_ne hz.2 (fun e => by rw [e] at he; exact hy.ne he)
  have hp := hd z hz he
  have hs := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt.tendsto_slope_zero_right
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ z+t < y ∧ q < f (z+t) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hzy)),
      hs.eventually (Ioi_mem_nhds hp)] with t ht hu hv
    change 0 < t at ht
    change t < y-z at hu
    change 0 < t⁻¹ * (f (z+t)-f z) at hv
    have hf : 0 < f (z+t)-f z := (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp hv
    exact ⟨ht,by linarith only [hu],by linarith only [hf,he]⟩
  obtain ⟨t,hp',hu,hv⟩ := ht.exists
  obtain ⟨w,hw,he'⟩ := intermediate_value_Icc' hu.le hc.continuousOn ⟨hy.le,hv.le⟩
  have hzw : z < w := lt_of_lt_of_le (by linarith only [hp']) hw.1
  exact hzw.not_ge (hm ⟨⟨hz.1.trans hzw.le,hw.2⟩,he'⟩)

theorem band_growth {f : ℝ → ℝ} {x y a b C : ℝ} (hc : Continuous f) (hxy : x ≤ y)
    (hx : f x ∈ Ioo a b) (hy : f y ∈ Ioo a b) (hC : 0 < C)
    (hd : ∀ z ∈ Icc x y, f z ∈ Ioo a b → C ≤ deriv f z) :
    C * (y-x) ≤ f y - f x := by
  have h (z : ℝ) (hz : z ∈ Icc x y) : f z ∈ Ioo a b := by
    constructor
    · by_contra! hn
      obtain ⟨q,hq,hxq⟩ := exists_between hx.1
      refine noDown hc hz.1 hxq (hn.trans_lt hq) ?_
      intro w hw he
      apply hC.trans_le (hd w ⟨hw.1, hw.2.trans hz.2⟩ ?_)
      rw [he]
      exact ⟨hq,hxq.trans hx.2⟩
    · by_contra! hn
      obtain ⟨q,hyq,hq⟩ := exists_between hy.2
      refine noDown hc hz.2 (hq.trans_le hn) hyq ?_
      intro w hw he
      apply hC.trans_le (hd w ⟨hz.1.trans hw.1, hw.2⟩ ?_)
      rw [he]
      exact ⟨hy.1.trans hyq,hq⟩
  have H (z : ℝ) (hz : z ∈ Icc x y) := hd z hz (h z hz)
  exact Cap75.Polar.growth hxy (fun z hz =>
    differentiableAt_of_deriv_ne_zero (hC.trans_le (H z hz)).ne') H

end
end Cap75.Upper.Polar
