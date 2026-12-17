import Quartic75.Exterior.PKBracket
import Quartic75.LateSlope

/-!
# Secant bounds for the rescaled test

An interior zero and a curvature bound control the size of the
test relative to its own derivative. This gives a lower bound for
the difference between the derivative and the value, the quantity
needed when removing the exponential normalization.
-/

namespace PKChord.Bracket
noncomputable section
open Set
set_option autoImplicit false
variable {j : Bool} (B : Bracket j)

private def rate : Fin 4 → ℝ := ![1/(4*10^14),1/(4*10^17),1/(4*10^23),1/(4*10^42)]

private theorem numbers (i : Fin 4) :
    1/(4*10^42) ≤ rate i ∧ rate i * widthMax i ≤ margin i ∧
    10^35*widthMax i ≤ rate i ∧ widthMax i ≤ 1/4 ∧ 1/10^126 ≤ margin i := by
  fin_cases i <;> norm_num [rate,widthMax,margin]

theorem margin_min : 1/10^126 ≤ margin B.tier := (numbers B.tier).2.2.2.2

private theorem rate_pos : 0 < rate B.tier := lt_of_lt_of_le (by positivity) (numbers B.tier).1

private theorem distance {x y : ℝ} (hx : x ∈ Icc B.lo B.hi) (hy : y ∈ Icc B.lo B.hi) :
    |x-y| ≤ widthMax B.tier := by
  rw [abs_le]
  constructor <;> linarith only [B.width,hx.1,hx.2,hy.1,hy.2]

private theorem secant (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (N j) x) :
    ∃ c ∈ Icc B.lo B.hi, 2*rate B.tier < |deriv (N j) c| := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (N j) B.ordered
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr B.ordered)]
  apply (lt_div_iff₀ (sub_pos.mpr B.ordered)).mpr
  have hh := le_abs_self (B.sign * ((N j) B.hi - (N j) B.lo))
  rw [abs_mul,B.abs_sign,one_mul,mul_sub] at hh
  have hm := (mul_le_mul_of_nonneg_left B.width B.rate_pos.le).trans (numbers B.tier).2.1
  linarith only [hm,hh,B.pos,B.neg]

theorem net_slope (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (N j) x)
    (hd₂ : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (deriv (N j)) x)
    (hc : ∀ x ∈ Icc B.lo B.hi, |deriv (deriv (N j)) x| ≤ 10^35)
    {x : ℝ} (hx : x ∈ Icc B.lo B.hi) : 1/10^43 < |deriv (N j) x - (N j) x| := by
  have hm : 0 < margin B.tier := lt_of_lt_of_le (by positivity) B.margin_min
  obtain ⟨y,hy,he⟩ := Quartic75.Exterior.exists_zero B.ordered
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (B.neg.trans (neg_neg_of_pos hm)) (hm.trans B.pos)
  have hy' := Ioo_subset_Icc_self hy
  have H (t : ℝ) (ht : t ∈ Icc B.lo B.hi) :
      |deriv (N j) t| ≤ |deriv (N j) x| + rate B.tier := by
    have hk := Convex.norm_image_sub_le_of_norm_deriv_le hd₂
      (show ∀ u ∈ Icc B.lo B.hi, ‖deriv (deriv (N j)) u‖ ≤ 10^35 from hc)
      (convex_Icc _ _) hx ht
    simp only [Real.norm_eq_abs] at hk
    have hh := B.distance ht hx
    linarith only [abs_sub_abs_le_abs_sub (deriv (N j) t) (deriv (N j) x),hk,hh,(numbers B.tier).2.2.1]
  obtain ⟨t,ht,hd'⟩ := B.secant hd
  have hsmall : rate B.tier < |deriv (N j) x| := by linarith only [H t ht,hd']
  have hN := Convex.norm_image_sub_le_of_norm_deriv_le hd
    (show ∀ t ∈ Icc B.lo B.hi, ‖deriv (N j) t‖ ≤ |deriv (N j) x| + rate B.tier from H)
    (convex_Icc _ _) hy' hx
  simp only [Real.norm_eq_abs,he,sub_zero] at hN
  have hb := mul_le_mul_of_nonneg_left ((B.distance hx hy').trans (numbers B.tier).2.2.2.1)
    (add_nonneg (abs_nonneg (deriv (N j) x)) B.rate_pos.le)
  linarith only [hN,hsmall,hb,(numbers B.tier).1,abs_sub_abs_le_abs_sub (deriv (N j) x) ((N j) x)]

#print axioms net_slope
end
end PKChord.Bracket


