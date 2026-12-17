import Quartic75.Exterior.EPData

/-! # A logarithm and its partial derivatives away from zero -/
namespace Peak75.Energy
noncomputable section
open Function Filter
open scoped Topology
set_option autoImplicit false
variable {x y d : ℝ}

theorem log_size (hx : 1/(2*G) ≤ x) (hu : |x| ≤ G^3) : |Real.log x| ≤ G^3 := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hp := (one_div_pos.mpr hG).trans_le hx
  have hi : x⁻¹ ≤ 2*G := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ hG).mp hx]
  have hv : 2*G ≤ G^3 := by
    simpa only [pow_one] using (G_step (show 2 ≤ G by linarith only [G_ten]) 1).trans
      (G_mono (n:=3) (by decide))
  have hn := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hn
  rw [abs_le]
  constructor
  · linarith only [hn,hi,hv]
  · linarith only [Real.log_le_sub_one_of_pos hp,(le_abs_self x).trans hu]

private theorem log_gap (hx : 1/(2*G) ≤ x) (hy : 1/(2*G) ≤ y) :
    Real.log x-Real.log y ≤ 2*G*|x-y| := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hp := (one_div_pos.mpr hG).trans_le hx
  have hq := (one_div_pos.mpr hG).trans_le hy
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [show x/y-1 = (x-y)/y by field_simp,div_le_iff₀ hq]
  linarith only [le_abs_self (x-y),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hG).mp hy) (abs_nonneg (x-y))]

theorem log_lip (hx : 1/(2*G) ≤ x) (hy : 1/(2*G) ≤ y)
    (hd : 0 ≤ d) (h : |x-y| ≤ G^3*d) :
    |Real.log x-Real.log y| ≤ G^5*d := by
  have h' := log_gap hy hx
  rw [abs_sub_comm] at h'
  have hb : 2*G*|x-y| ≤ G^5*d := calc
    _ ≤ 2*G*(G^3*d) := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) G_pos.le)
    _ = (2*G^4)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (G_step (by linarith only [G_ten]) 4) hd
  exact abs_le.mpr ⟨by linarith only [h',hb],(log_gap hx hy).trans hb⟩

theorem inv_cost : 4*(2*G+1)^3*(G^3+1)^2 ≤ G^10 := by
  have h := G_pos
  have hu : 1 ≤ G^3 := one_le_pow₀ G_one
  calc
    _ ≤ 4*(3*G)^3*(2*G^3)^2 := by gcongr <;> linarith only [G_ten,hu]
    _ = 432*G^9 := by ring
    _ ≤ _ := G_step (le_trans (by norm_num) (G_ge 3 (by decide))) 9

theorem log_cost : 4*G^3*G^10 ≤ G^14 := by
  rw [show 4*G^3*G^10 = 4*G^13 by ring]
  exact G_step (by linarith only [G_ten]) 13

variable {f : ℝ → ℝ → ℝ}

theorem log_first (h : ContDiffAt ℝ 2 (uncurry f) (x,y)) (hu : f x y ≠ 0) :
    uncurry (fun x y => d1 f x y * (f x y)⁻¹) =ᶠ[𝓝 (x,y)]
      uncurry (d1 (fun x y => Real.log (f x y))) := by
  filter_upwards [h.eventually (by simp),h.continuousAt.eventually_ne hu] with z hz hn
  exact ((d1_has (hz.differentiableAt (by norm_num))).log hn).deriv.symm

theorem log_second (h : ContDiffAt ℝ 2 (uncurry f) (x,y)) (hu : f x y ≠ 0) :
    uncurry (fun x y => d2 f x y * (f x y)⁻¹) =ᶠ[𝓝 (x,y)]
      uncurry (d2 (fun x y => Real.log (f x y))) := by
  filter_upwards [h.eventually (by simp),h.continuousAt.eventually_ne hu] with z hz hn
  exact ((d2_has (hz.differentiableAt (by norm_num))).log hn).deriv.symm

end
end Peak75.Energy
