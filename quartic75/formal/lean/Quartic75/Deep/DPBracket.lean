import Quartic75.Deep.DPData
import Quartic75.LateSlope

/-! # Sign and width certificate for one logarithmic turn interval -/

namespace DeepChord
noncomputable section
open Set Quartic75
set_option autoImplicit false

structure Bracket where
  lo : ℝ
  hi : ℝ
  sign : ℝ
  abs_sign : |sign| = 1
  ordered : lo < hi
  good : ∀ l ∈ Icc lo hi, Good l
  width : hi-lo ≤ 1/10^38
  neg : sign*N lo < -(1/10^160)
  pos : 1/10^160 < sign*N hi

theorem Bracket.good_lo (B : Bracket) : Good B.lo := B.good _ ⟨le_rfl,B.ordered.le⟩
theorem Bracket.good_hi (B : Bracket) : Good B.hi := B.good _ ⟨B.ordered.le,le_rfl⟩

namespace Bracket
variable (B : Bracket)

private theorem distance {x y : ℝ} (hx : x ∈ Icc B.lo B.hi) (hy : y ∈ Icc B.lo B.hi) :
    |x-y| ≤ 1/10^38 := by
  rw [abs_le]
  constructor <;> linarith only [B.width,hx.1,hx.2,hy.1,hy.2]

private theorem secant (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ N x) :
    ∃ c ∈ Icc B.lo B.hi, 2/10^122 < |deriv N c| := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope N B.ordered
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr B.ordered)]
  apply (lt_div_iff₀ (sub_pos.mpr B.ordered)).mpr
  have hh := le_abs_self (B.sign * (N B.hi - N B.lo))
  rw [abs_mul,B.abs_sign,one_mul,mul_sub] at hh
  linarith only [B.width,hh,B.pos,B.neg]

theorem net_slope (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ N x)
    (hd₂ : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (deriv N) x)
    (hc : ∀ x ∈ Icc B.lo B.hi, |deriv (deriv N) x| ≤ 2/10^86)
    {x : ℝ} (hx : x ∈ Icc B.lo B.hi) : 1/10^123 < |deriv N x - N x| := by
  have hm : (0:ℝ) < 1/10^160 := by positivity
  obtain ⟨y,hy,he⟩ := Quartic75.Exterior.exists_zero B.ordered
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (B.neg.trans (neg_neg_of_pos hm)) (hm.trans B.pos)
  have hy' := Ioo_subset_Icc_self hy
  have H (t : ℝ) (ht : t ∈ Icc B.lo B.hi) :
      |deriv N t| ≤ |deriv N x| + 1/10^122 := by
    have hk := Convex.norm_image_sub_le_of_norm_deriv_le hd₂
      (show ∀ u ∈ Icc B.lo B.hi, ‖deriv (deriv N) u‖ ≤ 2/10^86 from hc)
      (convex_Icc _ _) hx ht
    simp only [Real.norm_eq_abs] at hk
    have hh := B.distance ht hx
    linarith only [abs_sub_abs_le_abs_sub (deriv N t) (deriv N x),hk,hh]
  obtain ⟨t,ht,hd'⟩ := B.secant hd
  have hsmall : 1/10^122 < |deriv N x| := by linarith only [H t ht,hd']
  have hN := Convex.norm_image_sub_le_of_norm_deriv_le hd
    (show ∀ t ∈ Icc B.lo B.hi, ‖deriv N t‖ ≤ |deriv N x| + 1/10^122 from H)
    (convex_Icc _ _) hy' hx
  simp only [Real.norm_eq_abs,he,sub_zero] at hN
  have hb := mul_le_mul_of_nonneg_left ((B.distance hx hy').trans (show (1:ℝ)/10^38 ≤ 1/4 by norm_num))
    (add_nonneg (abs_nonneg (deriv N x)) (show (0:ℝ) ≤ 1/10^122 by positivity))
  linarith only [hN,hsmall,hb,abs_sub_abs_le_abs_sub (deriv N x) (N x)]

#print axioms net_slope
end Bracket
end
end DeepChord


