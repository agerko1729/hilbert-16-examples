import Quartic77.Upper.Arc

/-! A continuous choice of a clamped transverse nullcline. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Null
open MeasureTheory
variable {a b c d s : ℝ} {A B D v : ℝ → ℝ → ℝ}

def clip (a b x : ℝ) := max a (min b x)
theorem clip_in (h : a ≤ b) (x : ℝ) : clip a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
theorem clip_eq {x : ℝ} (h : x ∈ Icc a b) : clip a b x = x := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]
theorem clip_c (a b : ℝ) : Continuous (clip a b) := by unfold clip;fun_prop

def Box (a b c d : ℝ) := Icc a b ×ˢ Icc c d
def extend (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  f (clip a b x) (clip c d y)
theorem extension (h : a ≤ b) (h' : c ≤ d) (hv : ContinuousOn (uncurry v) (Box a b c d)) :
    Continuous (uncurry (extend a b c d v)) :=
  hv.comp_continuous (((clip_c _ _).comp continuous_fst).prodMk ((clip_c _ _).comp continuous_snd))
    (fun _ => ⟨clip_in h _,clip_in h' _⟩)

structure Pinned (a b : ℝ) (v : ℝ → ℝ) (z : ℝ) : Prop where
  mem : z ∈ Icc a b
  left : ∀ x ∈ Ico a b, x < z ↔ 0 < v x
  right : ∀ x ∈ Ioc a b, z < x ↔ v x < 0

theorem find {v : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn v (Icc a b))
    (hm : StrictAntiOn v (Icc a b)) : ∃ z, Pinned a b v z := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  rcases le_total (v a) 0 with h|h
  · refine ⟨a,ha,?_,?_⟩
    · intro x hx
      have hv := (hm.antitoneOn ha (Ico_subset_Icc_self hx) hx.1).trans h
      exact iff_of_false hx.1.not_gt hv.not_gt
    · intro x hx; exact iff_of_true hx.1 ((hm ha (Ioc_subset_Icc_self hx) hx.1).trans_le h)
  rcases le_total 0 (v b) with h'|h'
  · refine ⟨b,hb,?_,?_⟩
    · intro x hx; exact iff_of_true hx.2 (h'.trans_lt (hm (Ico_subset_Icc_self hx) hb hx.2))
    · intro x hx
      have hv := h'.trans (hm.antitoneOn (Ioc_subset_Icc_self hx) hb hx.2)
      exact iff_of_false hx.2.not_gt hv.not_gt
  obtain ⟨z,hz,hv⟩ := intermediate_value_Icc' hab.le hc ⟨h',h⟩
  have h₁ {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : x < y ↔ v y < v x :=
    ⟨hm hx hy,fun he => lt_of_not_ge (fun hh => he.not_ge (hm.antitoneOn hy hx hh))⟩
  refine ⟨z,hz,?_,?_⟩
  · intro x hx;rw [h₁ (Ico_subset_Icc_self hx) hz,hv]
  · intro x hx;rw [h₁ hz (Ioc_subset_Icc_self hx),hv]

structure Rule (a b c d s : ℝ) (A B D v : ℝ → ℝ → ℝ) : Prop where
  ab : a < b
  cd : c < d
  cA : ContinuousOn (uncurry A) (Box a b c d)
  cB : ContinuousOn (uncurry B) (Box a b c d)
  cD : ContinuousOn (uncurry D) (Box a b c d)
  cv : ContinuousOn (uncurry v) (Box a b c d)
  dA : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (A x) (D x y) y
  curl : ∀ x ∈ Ioo a b, ∀ y ∈ Icc c d, ∃ w, HasDerivAt (fun z => B z y) w x ∧ 0 < s*(w-D x y)
  anti : ∀ y ∈ Icc c d, StrictAntiOn (fun x => v x y) (Icc a b)

namespace Rule
variable (h : Rule a b c d s A B D v)
include h
theorem root : ∃ Z : ℝ → ℝ, Continuous Z ∧
    ∀ y ∈ Icc c d, Pinned a b (fun x => v x y) (Z y) := by
  let V := extend a b c d v
  have hc : Continuous (uncurry V) := extension h.ab.le h.cd.le h.cv
  have hv (y : ℝ) : ∃ z, Pinned a b (fun x => V x y) z := by
    apply find h.ab (hc.uncurry_right _).continuousOn
    intro i hi j hj hij
    simp only [V,extend,clip_eq hi,clip_eq hj]
    exact h.anti _ (clip_in h.cd.le y) hi hj hij
  choose Z hz using hv
  refine ⟨Z,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro y
    apply tendsto_order.mpr
    constructor
    · intro x hx
      rcases lt_or_ge x a with he|he
      · exact Eventually.of_forall (fun j => he.trans_le (hz j).mem.1)
      have hs : x ∈ Ico a b := ⟨he,hx.trans_le (hz y).mem.2⟩
      have hp := ((hz y).left _ hs).mp hx
      filter_upwards [(hc.uncurry_left x).continuousAt.eventually (lt_mem_nhds hp)] with j hj
      exact ((hz j).left _ hs).mpr hj
    · intro x hx
      rcases lt_or_ge b x with he|he
      · exact Eventually.of_forall (fun j => lt_of_le_of_lt (hz j).mem.2 he)
      have hs : x ∈ Ioc a b := ⟨(hz y).mem.1.trans_lt hx,he⟩
      have hp := ((hz y).right _ hs).mp hx
      filter_upwards [(hc.uncurry_left x).continuousAt.eventually (gt_mem_nhds hp)] with j hj
      exact ((hz j).right _ hs).mpr hj
  · intro y hy
    refine ⟨(hz y).mem,?_,?_⟩
    · intro x hx;simpa only [V,extend,clip_eq (Ico_subset_Icc_self hx),clip_eq hy] using (hz y).left x hx
    · intro x hx;simpa only [V,extend,clip_eq (Ioc_subset_Icc_self hx),clip_eq hy] using (hz y).right x hx
end Rule
end Null

end
end Quartic77.Upper
