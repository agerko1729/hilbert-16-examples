import Quartic75.Exterior.EPNominalSigns

/-! # The cut is met at exactly two angles of the lower peak -/
namespace Peak75.Nominal.Graph
open Set
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {h s t : ℝ}

private theorem root {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0) :
    ∃ s ∈ Ioo i j, f s = 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hij hf.continuousOn ⟨hj.le,hi.le⟩
  refine ⟨s,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne hs.1 (fun e => hi.ne' (e ▸ he))
  · exact lt_of_le_of_ne hs.2 (fun e => hj.ne (e ▸ he))

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0)
    (hu : ∀ s ∈ Ioo i j, ∀ t ∈ Ioo i j, f s = 0 → f t = 0 → s = t) :
    ∃ q ∈ Ioo i j, f q = 0 ∧ (∀ s ∈ Icc i q, 0 ≤ f s) ∧
      ∀ s ∈ Icc q j, f s ≤ 0 := by
  obtain ⟨q,hq,he⟩ := root hf hij hi hj
  refine ⟨q,hq,he,?_,?_⟩
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.1 hi hn
    have hlt := ht.2.trans_le hs.2
    exact hlt.ne (hu t ⟨ht.1,hlt.trans hq.2⟩ q hq het he)
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.2 hn hj
    have hlt := hs.1.trans_lt ht.1
    exact hlt.ne (hu q hq t ⟨hq.1.trans hlt,ht.2⟩ he het)

private theorem cos_mono : StrictMonoOn Real.cos (Icc π (2*π)) := by
  intro x hx y hy hxy
  have hh (x : ℝ) (hx : x ∈ Icc π (2*π)) : x-π ∈ Icc 0 π :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hp := Real.strictAntiOn_cos (hh x hx) (hh y hy) (sub_lt_sub_right hxy π)
  rwa [Real.cos_sub_pi,Real.cos_sub_pi,neg_lt_neg_iff] at hp

private theorem cos_mid : Real.cos mid = 0 := by
  rw [mid,Real.cos_add,Real.sin_pi,Real.cos_pi_div_two]
  ring

variable (D : Graph false h)

private theorem hit_eq (hs : s ∈ Icc π (2*π)) (ht : t ∈ Icc π (2*π))
    (hy : D.y s = 0) (hy' : D.y t = 0) (hx : D.x s = D.x t) : s = t := by
  have hv : D.v s = D.v t := by
    have h₁ := D.abscissa hy.le
    rw [hx] at h₁
    linarith only [h₁,D.abscissa hy'.le]
  have hf (r : ℝ) : (D.v r-v0)^2+(D.y r-1)^2 = (D.r r)^2 := by
    unfold v y V Y
    linear_combination (D.r r)^2 * Real.sin_sq_add_cos_sq r
  have he : (D.r s)^2 = (D.r t)^2 := by rw [← hf,← hf,hv,hy,hy']
  have hrr : D.r s = D.r t := by nlinarith only [he,D.positive s,D.positive t]
  unfold v V at hv
  rw [hrr] at hv
  exact cos_mono.injOn hs ht (mul_left_cancel₀ (D.positive t).ne' (add_left_cancel hv))

private theorem before {s : ℝ} (hs : s ∈ Ioo π mid) : s ∈ Icc π (2*π) :=
  ⟨hs.1.le,(hs.2.trans mid_between.2).le⟩
private theorem after {s : ℝ} (hs : s ∈ Ioo mid (2*π)) : s ∈ Icc π (2*π) :=
  ⟨(mid_between.1.trans hs.1).le,hs.2.le⟩

private theorem hits (hs : s ∈ Ioo π mid) (ht : t ∈ Ioo mid (2*π))
    (hy : D.y s = 0) (hy' : D.y t = 0) : Contacts (F0-h) (D.x t) (D.x s) := by
  have hmid : mid ∈ Icc π (2*π) := ⟨mid_between.1.le,mid_between.2.le⟩
  have h₁ := cos_mono (before hs) hmid hs.2
  have h₂ := cos_mono hmid (after ht) ht.1
  rw [cos_mid] at h₁ h₂
  have hv : D.v s < D.v t := by
    unfold v V
    linarith only [mul_neg_of_pos_of_neg (D.positive s) h₁,mul_pos (D.positive t) h₂]
  have he : D.x t < D.x s := by
    apply lt_of_mul_lt_mul_left _ Coords.c_pos.le
    linarith only [D.abscissa hy.le,D.abscissa hy'.le,hv]
  obtain ⟨hs',hu,he'⟩ := D.contact hy
  obtain ⟨_,hw,hf⟩ := D.contact hy'
  exact ⟨he,hs',hw,hu,hf,he'⟩

structure Slices (s t : ℝ) : Prop where
  first : π < s
  middle : s < t
  last : t < 2*π
  contacts : Contacts (F0-h) (D.x t) (D.x s)
  first_arc : ∀ x ∈ Icc π s, 0 ≤ D.y x
  wall : ∀ x ∈ Icc s t, D.y x ≤ 0
  last_arc : ∀ x ∈ Icc t (2*π), 0 ≤ D.y x

theorem slices (hh : 0 < h) : ∃ s t, D.Slices s t := by
  have ha : 0 < D.y π := by rw [D.y_one Real.sin_pi]; exact zero_lt_one
  have hb := D.mid_y hh
  have hc : 0 < D.y (2*π) := by rw [D.y_one Real.sin_two_pi]; exact zero_lt_one
  obtain ⟨a,ha',he⟩ := root D.y_cont mid_between.1.le ha hb
  obtain ⟨b,hb',hf⟩ := root (f:=fun x => -D.y x) D.y_cont.neg mid_between.2.le
    (neg_pos.mpr hb) (neg_neg_of_pos hc)
  rw [neg_eq_zero] at hf
  have noMore {x : ℝ} (hx : x ∈ Icc π (2*π)) (hy : D.y x = 0) : x = a ∨ x = b := by
    obtain ⟨hn,hp,ht⟩ := D.contact hy
    rcases (D.hits ha' hb' he hf).root hn hp ht with ht | ht
    · exact Or.inr (D.hit_eq hx (after hb') hy hf ht)
    · exact Or.inl (D.hit_eq hx (before ha') hy he ht)
  have uniq₁ {s : ℝ} (hs : s ∈ Ioo π mid) (hy : D.y s = 0) : s = a :=
    (noMore (before hs) hy).resolve_right (hs.2.trans hb'.1).ne
  have uniq₂ {s : ℝ} (hs : s ∈ Ioo mid (2*π)) (hy : -D.y s = 0) : s = b :=
    (noMore (after hs) (neg_eq_zero.mp hy)).resolve_left (ha'.2.trans hs.1).ne'
  obtain ⟨s,hs,hs',hp,hq⟩ := crossing D.y_cont mid_between.1.le ha hb
    (fun _ ht _ ht' he hf => (uniq₁ ht he).trans (uniq₁ ht' hf).symm)
  obtain ⟨t,ht,ht',hr,hl⟩ := crossing (f:=fun x => -D.y x) D.y_cont.neg mid_between.2.le
    (neg_pos.mpr hb) (neg_neg_of_pos hc)
    (fun _ ht _ ht' he hf => (uniq₂ ht he).trans (uniq₂ ht' hf).symm)
  refine ⟨s,t,hs.1,hs.2.trans ht.1,ht.2,D.hits hs ht hs' (neg_eq_zero.mp ht'),hp,?_,?_⟩
  · intro x hx
    rcases le_total x mid with h | h
    · exact hq x ⟨hx.1,h⟩
    · exact neg_nonneg.mp (hr x ⟨h,hx.2⟩)
  · exact fun x hx => neg_nonpos.mp (hl x hx)

end
end Peak75.Nominal.Graph

