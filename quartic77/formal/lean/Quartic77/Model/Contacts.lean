import Quartic77.Model.Curvature
import Quartic77.Model.Partials

/-! # The two contacts and their distances from tangency -/
namespace Quartic77.Chord
open Fixed Fixed.Dyadic Center77.Nominal Set
noncomputable section

def L (h : ℝ) := (ends h).1
def R (h : ℝ) := (ends h).2
def band (i : Bool) := Ioo (0:ℝ) ((rad i)^2)

variable {x y h : ℝ} {i : Bool}

theorem Patch.horiz (hp : Patch i x y) : HasDerivAt (fun t => F t y) (Fx x y) x := by
  obtain ⟨hq,hk,_⟩ := hp.near.chart
  simpa using F_deriv (hasDerivAt_id' x) (hasDerivAt_const x y) hq.ne' hk.ne'

theorem Patch.vert (hp : Patch i x y) : HasDerivAt (F x) (Fy x y) y := by
  obtain ⟨hq,hk,_⟩ := hp.near.chart
  simpa using F_deriv (hasDerivAt_const y x) (hasDerivAt_id' y) hq.ne' hk.ne'

theorem wall_deriv (hx : |x-ξ| ≤ rad i) :
    HasDerivAt Contact.height (Fx x wall) x :=
  (patch_wall hx).horiz

theorem wall_model (hx : |x-ξ| ≤ rad i) :
    |κ^2*(Contact.height x-Chart.T)+(x-ξ)^2| ≤ (rad i)^2*|x-ξ| := by
  let a := ξ-rad i
  let b := ξ+rad i
  let f := fun t => κ^2*(Contact.height t-Chart.T)+(t-ξ)^2
  let g := fun t => κ^2*Fx t wall + 2*(t-ξ)
  have hm (t : ℝ) : t ∈ Icc a b ↔ |t-ξ| ≤ rad i := by
    rw [abs_le,mem_Icc]
    unfold a b
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
    have hp := ((wall_deriv ((hm t).mp ht)).sub_const Chart.T).const_mul (κ^2)
    apply (hp.add (((hasDerivAt_id' t).sub_const ξ).pow 2)).hasDerivWithinAt.congr_deriv
    simp only [g]; ring
  have he (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ rad i ^ 2 := wall_slope ((hm t).mp ht)
  have ha : ξ ∈ Icc a b := (hm _).mpr (by simpa using (rad_pos i).le)
  have hf := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd he ha ((hm x).mpr hx)
  have h0 : f ξ = 0 := by
    unfold f; rw [Contact.contact_eq]; ring
  rw [h0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hf
  exact hf

theorem wall_ends (hx : |x-ξ| = rad i) (hh : h ∈ band i) :
    Contact.height x < Chart.T-h := by
  have ht := (abs_le.mp (wall_model hx.le)).2
  rw [←sq_abs (x-ξ),hx] at ht
  have hb : κ^2 ≤ 93/100 := by nlinarith only [κ_range.1, κ_range.2]
  have hq : κ^2*h ≤ (93/100)*(rad i)^2 :=
    mul_le_mul hb hh.2.le hh.1.le (by norm_num)
  have he := mul_le_mul_of_nonneg_left (rad_small i) (sq_nonneg (rad i))
  by_contra! hn
  have hg := mul_le_mul_of_nonneg_left hn (sq_nonneg κ)
  linarith only [ht,hq,he,hg,sq_pos_of_pos (rad_pos i)]

structure Endpoints (i : Bool) (h : ℝ) : Prop where
  contacts : Contacts h (L h) (R h)
  smallL : ξ-rad i < L h
  smallR : R h < ξ+rad i

theorem Endpoints.small (e : Endpoints i h) (hx : x ∈ Icc (L h) (R h)) : |x-ξ| < rad i := by
  rw [abs_lt]; constructor <;> linarith only [hx.1,hx.2,e.smallL,e.smallR]

theorem endpoints (hh : h ∈ band i) : Endpoints i h := by
  let a := ξ-rad i
  let b := ξ+rad i
  have hp := rad_pos i
  have hl : a < ξ := sub_lt_self _ hp
  have hr : ξ < b := lt_add_of_pos_right _ hp
  have ha : |a-ξ| = rad i := by rw [show a-ξ = -(rad i) by unfold a;ring,abs_neg,abs_of_pos hp]
  have hb : |b-ξ| = rad i := by rw [show b-ξ = rad i by unfold b;ring,abs_of_pos hp]
  have hlow (x : ℝ) (hx : x ∈ Icc a b) : |x-ξ| ≤ rad i := by
    rw [abs_le]
    change ξ-rad i ≤ x ∧ x ≤ ξ+rad i at hx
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

theorem position {t : ℝ} (ht : 0 < t) (hx : |x-ξ| ≤ rad i)
    (he : Contact.height x = Chart.T-t^2) :
    |(|x-ξ| - κ*t)| ≤ rad i ^ 2 := by
  have e := wall_model hx
  rw [he,←sq_abs (x-ξ)] at e
  have e' : κ^2*(Chart.T-t^2-Chart.T)+|x-ξ|^2 =
      (|x-ξ| - κ*t)*(|x-ξ| + κ*t) := by ring
  have hp : 0 < |x-ξ| + κ*t := add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos κ_pos ht)
  rw [e',abs_mul,abs_of_pos hp] at e
  exact le_of_mul_le_mul_right
    (e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos κ_pos ht).le)
      (sq_nonneg _))) hp

theorem positions {t : ℝ} (ht : 0 < t) (e : Endpoints i (t^2)) :
    |L (t^2)-ξ+κ*t| ≤ (rad i)^2 ∧ |R (t^2)-ξ-κ*t| ≤ (rad i)^2 := by
  have hl := position ht (e.small ⟨le_rfl,e.contacts.ab.le⟩).le e.contacts.left
  have hr := position ht (e.small ⟨e.contacts.ab.le,le_rfl⟩).le e.contacts.right
  have a : L (t^2) < ξ := e.contacts.a_lt
  have b : ξ < R (t^2) := e.contacts.b_gt
  rw [abs_of_neg (sub_neg.mpr a),sub_eq_add_neg,←neg_add,abs_neg] at hl
  rw [abs_of_pos (sub_pos.mpr b)] at hr
  exact ⟨hl,hr⟩

end
end Quartic77.Chord
