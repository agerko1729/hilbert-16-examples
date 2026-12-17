import Quartic77.Flow.CCData
import Quartic77.Flow.CCNominalContacts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two contact angles in the two central charts

At each angular zero of Y the physical abscissa is a contact.
On each half-turn the sign of sin selects a single contact, and
the contact abscissa determines the angle uniquely.
-/

noncomputable section
namespace Center77.Nominal
open Set
set_option autoImplicit false

local notation "π" => Real.pi

def X (r : ℝ → ℝ) (s : ℝ) := r s * Real.sin s
def Y (k : Bool) (r : ℝ → ℝ) (s : ℝ) := offset k + r s * Real.cos s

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

variable {k : Bool} {r : ℝ → ℝ} {s t : ℝ}

private theorem cos_eq (hs : 0 < r s) (ht : 0 < r t)
    (hx : xi+X r s = xi+X r t) (hy : Y k r s = Y k r t) :
    Real.cos s = Real.cos t := by
  have H (q : ℝ) : (X r q)^2 + (Y k r q - offset k)^2 = (r q)^2 := by
    unfold X Y
    linear_combination (r q)^2 * Real.sin_sq_add_cos_sq q
  have he : (r s)^2 = (r t)^2 := by rw [← H s,← H t,add_left_cancel hx,hy]
  have hr : r s = r t := by nlinarith only [he,hs,ht]
  unfold Y at hy
  rw [hr] at hy
  exact mul_left_cancel₀ ht.ne' (add_left_cancel hy)

private theorem offset_nonneg : 0 ≤ offset k := by cases k <;> norm_num [offset]

private theorem Y_zero (hp : 0 < r 0) : 0 < Y k r 0 := by
  rw [Y,Real.cos_zero,mul_one]
  exact add_pos_of_nonneg_of_pos offset_nonneg hp

private theorem Y_two (hp : 0 < r (2*π)) : 0 < Y k r (2*π) := by
  rw [Y,Real.cos_two_pi,mul_one]
  exact add_pos_of_nonneg_of_pos offset_nonneg hp

private theorem sin_last (hs : s ∈ Ioo π (2*π)) : Real.sin s < 0 := by
  rw [← Real.sin_sub_two_pi s]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hs.2]) (by linarith only [hs.1])

/-- At any positive deficit in the strip, two angular crossings supply
    admissible wall contacts on opposite sides of the maximum. -/
theorem angle_contacts {h : ℝ} (hr : Continuous r) (hp : ∀ s, 0 < r s) (hm : Y k r π < 0)
    (he : ∀ s, Y k r s = 0 →
      (0 < Quartic77.Fixed.Dyadic.Contact.Q (xi + X r s) ∧ 0 < Quartic77.Fixed.Dyadic.Contact.K (xi + X r s)) ∧
        Quartic77.Fixed.Dyadic.Contact.height (xi+X r s) = Quartic77.Fixed.Chart.T - h) :
    ∃ a b, Contacts h a b := by
  have hy : Continuous (Y k r) := continuous_const.add (hr.mul Real.continuous_cos)
  obtain ⟨i,hi,ei⟩ := root hy Real.pi_pos.le (Y_zero (hp 0)) hm
  obtain ⟨j,hj,ej⟩ := root (f:=fun s => -Y k r s) hy.neg (by linarith only [Real.pi_pos])
    (neg_pos.mpr hm) (neg_neg_of_pos (Y_two (hp (2*π))))
  have hx : 0 < X r i := mul_pos (hp i) (Real.sin_pos_of_mem_Ioo hi)
  have hz : X r j < 0 := mul_neg_of_pos_of_neg (hp j) (sin_last hj)
  have el := he j (neg_eq_zero.mp ej)
  have eu := he i ei
  exact ⟨xi+X r j,xi+X r i,by linarith only [hz],by linarith only [hx],el.1,eu.1,el.2,eu.2⟩

theorem angles {l u : ℝ} (hl : l < xi) (hu : xi < u)
    (hr : Continuous r) (hp : ∀ s, 0 < r s) (hm : Y k r π < 0)
    (he : ∀ s, Y k r s = 0 → xi+X r s = l ∨ xi+X r s = u) :
    ∃ i j : ℝ, 0 < i ∧ i < j ∧ j < 2*π ∧ xi+X r i = u ∧ xi+X r j = l ∧
      (∀ s ∈ Icc 0 i, 0 ≤ Y k r s) ∧ (∀ s ∈ Icc i j, Y k r s ≤ 0) ∧
      ∀ s ∈ Icc j (2*π), 0 ≤ Y k r s := by
  have hy : Continuous (Y k r) := continuous_const.add (hr.mul Real.continuous_cos)
  have h0 : 0 < Y k r 0 := Y_zero (hp 0)
  have h2 : 0 < Y k r (2*π) := Y_two (hp (2*π))
  have first {s : ℝ} (hs : s ∈ Ioo 0 π) (hz : Y k r s = 0) : xi+X r s = u := by
    have hx : 0 < X r s := mul_pos (hp s) (Real.sin_pos_of_mem_Ioo hs)
    exact (he s hz).resolve_left (by linarith only [hl,hx])
  have last {s : ℝ} (hs : s ∈ Ioo π (2*π)) (hz : Y k r s = 0) : xi+X r s = l := by
    have hx : X r s < 0 := mul_neg_of_pos_of_neg (hp s) (sin_last hs)
    exact (he s hz).resolve_right (by linarith only [hu,hx])
  obtain ⟨i,hi,hei,hli,hri⟩ := crossing hy Real.pi_pos.le h0 hm (by
    intro s hs t ht es et
    apply Real.injOn_cos (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    exact cos_eq (hp s) (hp t) ((first hs es).trans (first ht et).symm) (es.trans et.symm))
  have ht : π ≤ 2*π := by linarith only [Real.pi_pos]
  obtain ⟨j,hj,hej,hlj,hrj⟩ := crossing (f:= fun s => -Y k r s)
    hy.neg ht (neg_pos.mpr hm) (neg_neg_of_pos h2) (by
      intro s hs t hs' es et
      have ez := neg_eq_zero.mp es
      have ez' := neg_eq_zero.mp et
      have hc := cos_eq (hp s) (hp t) ((last hs ez).trans (last hs' ez').symm) (ez.trans ez'.symm)
      have range {q : ℝ} (hq : q ∈ Ioo π (2*π)) : q-π ∈ Icc 0 π :=
        ⟨by linarith only [hq.1],by linarith only [hq.2]⟩
      have ha : s-π = t-π := Real.injOn_cos (range hs) (range hs') (by rw [Real.cos_sub_pi,
        Real.cos_sub_pi,hc])
      exact sub_left_inj.mp ha)
  refine ⟨i,j,hi.1,hi.2.trans hj.1,hj.2,first hi hei,last hj (neg_eq_zero.mp hej),
    hli,?_,fun s hs => neg_nonpos.mp (hrj s hs)⟩
  intro s hs
  rcases le_total s π with a|a
  · exact hri s ⟨hs.1,a⟩
  · exact neg_nonneg.mp (hlj s ⟨a,hs.2⟩)

end Center77.Nominal
