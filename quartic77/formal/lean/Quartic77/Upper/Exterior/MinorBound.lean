import Quartic77.Upper.Exterior.MinorRatio

/-! # From a signed defect density to a cubic lower bound -/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Peak77.Nominal (Contacts Positive)
open ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F l r s c : ℝ}

theorem contacts_in (p : Contacts F l r) (hs : s ∈ Icc l r) :
    ok s ∧ (s-l)*(r-s) ≤ weight F s-1 := by
  have hp := mul_pos_of_neg_of_neg (p.order.trans p.neg) p.neg
  exact ⟨between p.left p.right hp hs,weight_ge (interpolant p.left p.right hp p.lo.ge p.hi.ge hs) hs⟩

theorem positive_in (p : Positive F l r) (hs : s ∈ Icc l r) :
    ok s ∧ (s-l)*(r-s) ≤ weight F s-1 := by
  have hp := mul_pos p.pos (p.pos.trans p.order)
  exact ⟨between p.left p.right hp hs,weight_ge (interpolant p.left p.right hp p.lo.ge p.hi.ge hs) hs⟩

theorem make_valid {j : Bool} (h : ok s ∧ (s-l)*(r-s) ≤ weight F s-1)
    (hs : s ∈ Icc l r) (hu : 0 < U j s) (hw : 0 < W j s) (hq : 4/100 ≤ Q s) : Valid j F s := by
  refine ⟨h.1,hu,hw,?_,?_⟩
  · change 0 ≤ (1-Peak77.p + Peak77.p*Q s+k F s)/delta
    apply div_nonneg _ delta_pos.le
    have hz := mul_le_mul_of_nonneg_left hq (show 0 ≤ Peak77.p by linarith only [Peak77.p_sharp.1])
    linarith only [hz,Peak77.p_sharp.2,k_pos F s]
  · rw [gap_eq h.1 F]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      ((mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)).trans h.2)) (k_pos F s).le

private def lift (l r c s : ℝ) := c*((r-l)*(s-l)^2/2-(s-l)^3/3)

private theorem lift_der (l r c s : ℝ) : HasDerivAt (lift l r c) (c*((s-l)*(r-s))) s := by
  have h := (hasDerivAt_id' s).sub_const l
  apply (((((h.pow 2).const_mul (r-l)).div_const 2).sub ((h.pow 3).div_const 3)).const_mul c).congr_deriv
  norm_num
  left; ring

theorem growth {v : ℝ → ℝ} (ho : l ≤ r)
    (he : ∀ s ∈ Icc l r, ∃ t, HasDerivAt v t s ∧ c*((s-l)*(r-s)) ≤ t) :
    c*(r-l)^3/6 ≤ v r-v l := by
  have hd {s : ℝ} (hs : s ∈ Icc l r) : ∃ w, HasDerivAt (v-lift l r c) w s ∧ 0 ≤ w := by
    obtain ⟨t,ht,hv⟩ := he s hs
    exact ⟨_,ht.sub (lift_der _ _ _ _),sub_nonneg.mpr hv⟩
  have hm : MonotoneOn (v-lift l r c) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      exact (hd hs).choose_spec.1.continuousAt.continuousWithinAt
    · intro s hs
      exact (hd (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨t,ht,hh⟩ := hd (interior_subset hs)
      rwa [ht.deriv]
  have hh := hm ⟨le_rfl,ho⟩ ⟨ho,le_rfl⟩ ho
  simp only [Pi.sub_apply,lift] at hh
  linarith only [hh]

theorem cubic_dev (hc : 1/10^7 ≤ c) (ho : (1/10:ℝ)^10000 ≤ r-l) :
    1/Peak77.G < c*(r-l)^3/6 := by
  have hi := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1/10)^10000) ho 3
  have hu := mul_le_mul hc hi (by positivity) (by linarith only [hc])
  have hm : (1/10:ℝ)^30008 < (1/10^7)*((1/10)^10000)^3/6 := by
    rw [←pow_mul,show (30008:ℕ)=8+10000*3 by decide,pow_add]
    have hx : (1/10:ℝ)^8 < 1/10^7/6 := by norm_num
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hx (by positivity)
  have hg : 1/Peak77.G ≤ (1/10:ℝ)^30008 := by
    unfold Peak77.G
    rw [←one_div_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact (hg.trans_lt hm).trans_le (div_le_div_of_nonneg_right hu (by norm_num))

end
end Lower77.Wall
