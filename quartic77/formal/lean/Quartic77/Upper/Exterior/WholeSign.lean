import Quartic77.Upper.Exterior.WholePair

/-! # One sign change with respect to the height after subtracting an exact derivative -/
namespace Peak77.Whole
open Set
noncomputable section
set_option autoImplicit false
variable {x y : ℝ}

private def sec (x : ℝ) := E x/(C-x)
private def taper (x : ℝ) := Real.sqrt (A-x)/x
private def price (x : ℝ) := sec x*taper x

private theorem sec_down (h : x ≤ y) (hs : 0 < (C-x)*(C-y)) : sec y ≤ sec x := by
  have hx : C-x ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hy : C-y ≠ 0 := right_ne_zero_of_mul hs.ne'
  have id : (sec x-sec y)*((C-x)*(C-y)) = (y-x)*(a₂*((C-x)*(C-y))-E C) := by
    unfold sec
    field_simp
    unfold E Quartic77.Fixed.Dyadic.ChordForm.H₂ Quartic77.Fixed.Dyadic.ChordForm.H
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hs
  rw [id]
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (iC.le.trans (mul_pos a₂pos hs).le))

private theorem taper_down (hp : 0 < x) (h : x ≤ y) : taper y ≤ taper x :=
  div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (sub_le_sub_left h _)) hp h

private theorem taper_nn (hp : 0 ≤ x) : 0 ≤ taper x := div_nonneg (Real.sqrt_nonneg _) hp

private theorem price_down (hp : 0 < x) (h : x ≤ y) (hs : 0 < (C-x)*(C-y))
    (hc : 0 < price x ∨ 0 < price y) : price y ≤ price x := by
  have hv := sec_down h hs
  have hy := taper_nn (hp.le.trans h)
  have hl : 0 ≤ sec x := by
    rcases hc with hc|hc
    · exact (pos_of_mul_pos_left hc (taper_nn hp.le)).le
    · exact (pos_of_mul_pos_left hc hy).le.trans hv
  exact mul_le_mul hv (taper_down hp h) hy hl

private theorem price_id (hp : 0 < x) (hs : x ≠ C) :
    price x*(x*(C-x)) = coeff x := by
  unfold price sec taper coeff
  field_simp [hp.ne',sub_ne_zero.mpr hs.symm]

namespace Pair

variable (p : Pair)
def V := B p.lo
def adjusted (x : ℝ) := coeff x-p.rate*x*(C-x)
def density (x : ℝ) := x^2787*p.adjusted x

theorem adjusted_cont : Continuous p.adjusted :=
  coeff_cont.sub ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
theorem density_cont : Continuous p.density := (continuous_id.pow _).mul p.adjusted_cont

private theorem adjust (hp : 0 < x) (hx : x ≠ C) :
    p.adjusted x = (price x-p.rate)*(x*(C-x)) := by
  rw [adjusted,←price_id hp hx]
  ring

private theorem rate_eq (hp : 0 < x) (hx : x ≠ C) (he : coeff x = p.rate*x*(C-x)) :
    price x = p.rate := by
  apply mul_right_cancel₀ (mul_ne_zero hp.ne' (sub_ne_zero.mpr hx.symm))
  rw [price_id hp hx,he,mul_assoc]

private theorem price_lo : price p.lo = p.rate := p.rate_eq p.pos p.left.ne p.match_lo
private theorem price_hi : price p.hi = p.rate := p.rate_eq (Cpos.trans p.right) p.right.ne' p.match_hi

private theorem adjust₁ (hx : 0 < x) (hy : x ≤ p.lo) : 0 ≤ p.adjusted x := by
  have hc := hy.trans_lt p.left
  rw [p.adjust hx hc.ne,←p.price_lo]
  have hr := price_down hx hy (mul_pos (sub_pos.mpr hc) (sub_pos.mpr p.left))
    (.inr (p.price_lo.symm ▸ p.positive))
  exact mul_nonneg (sub_nonneg.mpr hr) (mul_pos hx (sub_pos.mpr hc)).le

private theorem adjust₂ (hx : p.lo ≤ x) (hy : x < C) : p.adjusted x ≤ 0 := by
  have hp := p.pos.trans_le hx
  rw [p.adjust hp hy.ne,←p.price_lo]
  have hr := price_down p.pos hx (mul_pos (sub_pos.mpr p.left) (sub_pos.mpr hy))
    (.inl (p.price_lo.symm ▸ p.positive))
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (mul_pos hp (sub_pos.mpr hy)).le

private theorem adjust₃ (hx : C < x) (hy : x ≤ p.hi) : p.adjusted x ≤ 0 := by
  have hp := Cpos.trans hx
  rw [p.adjust hp hx.ne',←p.price_hi]
  have hr := price_down hp hy (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr p.right))
    (.inr (p.price_hi.symm ▸ p.positive))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) (mul_neg_of_pos_of_neg hp (sub_neg.mpr hx)).le

private theorem adjust₄ (hx : p.hi ≤ x) : 0 ≤ p.adjusted x := by
  have hc := p.right.trans_le hx
  have hp := Cpos.trans hc
  rw [p.adjust hp hc.ne',←p.price_hi]
  have hr := price_down (Cpos.trans p.right) hx
    (mul_pos_of_neg_of_neg (sub_neg.mpr p.right) (sub_neg.mpr hc))
    (.inl (p.price_hi.symm ▸ p.positive))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr) (mul_neg_of_pos_of_neg hp (sub_neg.mpr hc)).le

theorem sign (hx : x ∈ Icc 0 A) :
    (B x ≤ p.V ∧ 0 ≤ p.density x) ∨ (p.V ≤ B x ∧ p.density x ≤ 0) := by
  have hl : p.lo ∈ Icc 0 C := ⟨p.pos.le,p.left.le⟩
  have hr : p.hi ∈ Icc C A := ⟨p.right.le,p.stop.le⟩
  have hn := pow_nonneg hx.1 2787
  rcases lt_trichotomy x C with hc|rfl|hc
  · have ha : x ∈ Icc 0 C := ⟨hx.1,hc.le⟩
    rcases le_total x p.lo with hu|hu
    · refine .inl ⟨B_inc.monotoneOn ha hl hu,?_⟩
      rcases hx.1.eq_or_lt with rfl|hp
      · simp [density]
      · exact mul_nonneg hn (p.adjust₁ hp hu)
    · exact .inr ⟨B_inc.monotoneOn hl ha hu,mul_nonpos_of_nonneg_of_nonpos hn (p.adjust₂ hu hc)⟩
  · refine .inr ⟨B_max ⟨p.pos.le,(p.left.trans CA).le⟩,mul_nonpos_of_nonneg_of_nonpos hn ?_⟩
    simp only [adjusted,sub_self,mul_zero,sub_zero,coeff]
    exact mul_nonpos_of_nonpos_of_nonneg iC.le (Real.sqrt_nonneg _)
  · rw [V,p.eqn]
    have ha : x ∈ Icc C A := ⟨hc.le,hx.2⟩
    rcases le_total x p.hi with hu|hu
    · exact .inr ⟨B_dec.antitoneOn ha hr hu,mul_nonpos_of_nonneg_of_nonpos hn (p.adjust₃ hc hu)⟩
    · exact .inl ⟨B_dec.antitoneOn hr ha hu,mul_nonneg hn (p.adjust₄ hu)⟩

end Pair
end
end Peak77.Whole
