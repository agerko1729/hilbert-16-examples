import Quartic75.Exterior.PERegular
import Quartic75.Exterior.PEContactBounds
import Quartic75.Low.LOWallBox

/-! # Size and first derivative of the pole-free density -/
namespace PeakEarly
noncomputable section
open Quartic75 Set LateChord.ArcSize
open LowChord.Fractions (sl sr y0 y1 y2 y3 y4)
set_option autoImplicit false
variable {u : ℝ}

namespace Sizes

private theorem hsl : |sl| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.slF.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hsr : |sr| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.srF.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy0 : |y0| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.y0F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy1 : |y1| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.y1F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy2 : |y2| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.y2F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy3 : |y3| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.y3F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem hy4 : |y4| ≤ 1000 := by
  have h := LowChord.Fractions.Bound.y4F.range (-1000) 1000 1 (by decide +kernel)
  exact abs_le.mpr (by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,div_one] using h)

private theorem poly_step (hu : u ∈ band) : Step LowChord.Fractions.S u 5000 10000 := by
  have h := (idjet hu).step
  have h3 := (Step.const (l:=u) hy3).add (h.mul (Step.const hy4))
  have h2 := (Step.const (l:=u) hy2).add (h.mul h3)
  have h1 := (Step.const (l:=u) hy1).add (h.mul h2)
  exact ((Step.const hy0).add (h.mul h1)).mono (by norm_num) (by norm_num)

private theorem pole_step (hu : u ∈ band) : Step (fun t => (epX true-t)⁻¹) u 1 1 := by
  have hv : 1 ≤ epX true-u := by linarith only [LowChord.ep_right.1,hu.2]
  have hp := lt_of_lt_of_le zero_lt_one hv
  have hj : |epX true| ≤ 1 := abs_le.mpr
    ⟨by linarith only [LowChord.ep_right.1],by linarith only [LowChord.ep_right.2]⟩
  have hi : |(epX true-u)⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hp),← one_div]; exact (div_le_one hp).mpr hv
  exact (((Step.const hj).sub (idjet hu).step).inv hp.ne' hi).mono le_rfl (by norm_num)

theorem regular_step (hu : u ∈ band) : Step regular u (10^9) (10^9) := by
  have hq := (iqjet hu).step
  have hd := qstep hu
  have h1 := ((poly_step hu).sub (hd.scale (prod LateChord.WallSize.g_size m_size))).mul hq.sq
  have h2 := (hd.scale (prod hsl m_size)).mul hq
  have h3 := (pole_step hu).scale (LateChord.Wall.bs hsl hsr)
  have he : regular = fun t =>
      (LowChord.Fractions.S t-(Data.g:ℝ)*Chart.m*Q' t)*((Q t)⁻¹)^2 -
        sl*Chart.m*Q' t*(Q t)⁻¹ + (sl-sr)*(epX true-t)⁻¹ := by
    funext t; simp only [regular,div_eq_mul_inv,inv_pow]
  rw [he]
  exact ((h1.sub h2).add h3).mono (by norm_num) (by norm_num)

end Sizes

theorem regular_bound (hu : u ∈ Sizes.band) : |regular u| ≤ 10^9 := (Sizes.regular_step hu).val
theorem regular_diff (hu : u ∈ Sizes.band) : DifferentiableAt ℝ regular u := (Sizes.regular_step hu).d_at
theorem regular_der_bound (hu : u ∈ Sizes.band) : |deriv regular u| ≤ 10^9 := (Sizes.regular_step hu).first

end
end PeakEarly
