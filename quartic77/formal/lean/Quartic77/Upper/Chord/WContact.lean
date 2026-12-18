import Quartic77.Upper.Chord.WCurve

/-! # Wall contacts on the extended rectangle -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

variable {x y h : ℝ}

theorem wall_error (hx : |x-ξ| ≤ rad) :
    |κ^2*(Contact.height x-Chart.T)+(x-ξ)^2| ≤ (|x-ξ|/40 + 1/10^12)*|x-ξ| := by
  let a := ξ-|x-ξ|
  let b := ξ+|x-ξ|
  let f := fun t => κ^2*(Contact.height t-Chart.T)+(t-ξ)^2
  let g := fun t => κ^2*Fx t wall + 2*(t-ξ)
  have hm (t : ℝ) : t ∈ Icc a b ↔ |t-ξ| ≤ |x-ξ| := by
    rw [abs_le,mem_Icc]
    unfold a b
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
    have hp := ((wall_deriv (((hm t).mp ht).trans hx)).sub_const Chart.T).const_mul (κ^2)
    apply (hp.add (((hasDerivAt_id' t).sub_const ξ).pow 2)).hasDerivWithinAt.congr_deriv
    simp only [g]; ring
  have he (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ |x-ξ|/40 + 1/10^12 :=
    (slope_error (((hm t).mp ht).trans hx)).trans (by linarith only [(hm t).mp ht])
  have ha : ξ ∈ Icc a b := (hm _).mpr (by simp)
  have hf := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd he ha ((hm x).mpr le_rfl)
  have h0 : f ξ = 0 := by
    unfold f; rw [Contact.contact_eq]; ring
  rw [h0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hf
  exact hf

theorem wall_model (hx : |x-ξ| ≤ rad) :
    |κ^2*(Contact.height x-Chart.T)+(x-ξ)^2| ≤ rad^2*|x-ξ| :=
  (wall_error hx).trans (mul_le_mul_of_nonneg_right
    (by unfold rad at hx ⊢; linarith only [hx]) (abs_nonneg _))

theorem wall_ends (hx : |x-ξ| = rad) (hh : h ∈ band) :
    Contact.height x < Chart.T-h := by
  have ht := (abs_le.mp (wall_model hx.le)).2
  rw [←sq_abs (x-ξ),hx] at ht
  have hb : κ^2 ≤ 93/100 := by nlinarith only [κ_range.1, κ_range.2]
  have hq : κ^2*h ≤ (93/100)*rad^2 :=
    mul_le_mul hb hh.2.le hh.1.le (by norm_num)
  have he := mul_le_mul_of_nonneg_left rad_small (sq_nonneg rad)
  by_contra! hn
  have hg := mul_le_mul_of_nonneg_left hn (sq_nonneg κ)
  linarith only [ht,hq,he,hg,sq_pos_of_pos rad_pos]

structure Endpoints (h : ℝ) : Prop where
  contacts : Contacts h (L h) (R h)
  smallL : ξ-rad < L h
  smallR : R h < ξ+rad

theorem Endpoints.small (e : Endpoints h) (hx : x ∈ Icc (L h) (R h)) : |x-ξ| < rad := by
  rw [abs_lt]; constructor <;> linarith only [hx.1,hx.2,e.smallL,e.smallR]

theorem endpoints (hh : h ∈ band) : Endpoints h := by
  let a := ξ-rad
  let b := ξ+rad
  have hp := rad_pos
  have hl : a < ξ := sub_lt_self _ hp
  have hr : ξ < b := lt_add_of_pos_right _ hp
  have ha : |a-ξ| = rad := by rw [show a-ξ = -rad by unfold a;ring,abs_neg,abs_of_pos hp]
  have hb : |b-ξ| = rad := by rw [show b-ξ = rad by unfold b;ring,abs_of_pos hp]
  have hlow (x : ℝ) (hx : x ∈ Icc a b) : |x-ξ| ≤ rad := by
    rw [abs_le]
    change ξ-rad ≤ x ∧ x ≤ ξ+rad at hx
    constructor <;> linarith only [hx.1,hx.2]
  have hc : ContinuousOn Contact.height (Icc a b) :=
    fun _ hx => (wall_deriv (hlow _ hx)).continuousAt.continuousWithinAt
  have hm : Chart.T-h < Contact.height ξ := by rw [Contact.contact_eq]; linarith only [hh.1]
  obtain ⟨l,hl',he⟩ := intermediate_value_Ioo hl.le
   (hc.mono (Icc_subset_Icc le_rfl hr.le)) ⟨wall_ends ha hh,hm⟩
  obtain ⟨r,hr',hg⟩ := intermediate_value_Ioo' hr.le
   (hc.mono (Icc_subset_Icc hl.le le_rfl)) ⟨wall_ends hb hh,hm⟩
  have lpos := (patch_wall (hlow l ⟨hl'.1.le,(hl'.2.trans hr).le⟩)).near.chart
  have rpos := (patch_wall (hlow r ⟨(hl.trans hr'.1).le,hr'.2.le⟩)).near.chart
  have e : Contacts h l r :=
    ⟨hl'.2,hr'.1,⟨lpos.1,lpos.2.1⟩,⟨rpos.1,rpos.2.1⟩,he,hg⟩
  have eq₁ : L h = l := congrArg Prod.fst e.endpoints
  have eq₂ : R h = r := congrArg Prod.snd e.endpoints
  refine ⟨?_,?_,?_⟩
  · rwa [eq₁,eq₂]
  · rw [eq₁]; exact hl'.1
  · rw [eq₂]; exact hr'.2


end
end Quartic77.Chord.Wide
