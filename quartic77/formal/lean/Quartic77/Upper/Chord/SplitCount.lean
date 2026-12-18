import Quartic77.Upper.Chord.Stations

/-! # Counting by disjoint regions of the wall coordinate -/
namespace Low77.Arc
open Set Exact Center77.Upper
open Low77.Arc.Data (edge)
noncomputable section
variable {p j : Bool} {a t u l r q : ℤ} {n m : ℕ∞} {F : ℝ}

def limit (j : Bool) (l r : ℤ) (n : ℕ∞) := (zeros (actual j) (strip l r)).encard ≤ n

theorem limit.add (h : limit j a l n) (g : limit j l r m) : limit j a r (n+m) := by
  refine (encard_le_encard ?_).trans (bound_union h g)
  rintro F ⟨⟨hg,ha,hr⟩,hz⟩
  rcases le_total (x true F) (edge l) with hw|hw
  · exact .inl ⟨⟨hg,ha,hw⟩,hz⟩
  · exact .inr ⟨⟨hg,hw,hr⟩,hz⟩

theorem limit.empty (h : ∀ F ∈ strip l r, actual j F ≠ 0) : limit j l r 0 := by
  unfold limit
  have he : zeros (actual j) (strip l r) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun F hz => h F hz.1 hz.2
  rw [he,encard_empty]

theorem Pocket.initial (h : Pocket false 117436 t u l r q) (j : Bool) : limit j 117436 r 0 := by
  have hw := top_strip h.grid.A
  have ha : limit j 117436 l 0 := limit.empty (by
    intro F hf hz
    have hv := climbs h.head j hf (widen le_rfl (h.grid.width.le.trans h.grid.order) hw) hf.1.2
    rw [H_zero hz] at hv
    exact (top_value j).not_ge hv)
  have hb : limit j l r 0 :=
    limit.empty fun _ hf => h.exclude ⟨_,hw,(top_value j).le⟩ hf
  simpa only [add_zero] using ha.add hb

theorem Pocket.step {i : Fin 7} (h : Pocket p a t u l r q) (j : Bool)
    (hi : station i a t) : limit j a r 1 := by
  have ha : limit j a l 1 := encard_le_one_iff_subsingleton.mpr (one h.head j)
  have hb : limit j l r 0 := limit.empty fun _ hf => h.exclude (available j p hi) hf
  simpa only [add_zero] using ha.add hb

theorem finish (hg : Reached a) (h : test false 2 a 4194304) (j : Bool) :
    limit j a 4194304 0 := limit.empty (by
  intro F hf hz
  have hv := climbs h j (bottom_strip hg) hf hf.1.1
  rw [H_zero hz] at hv
  exact (bottom_value j).not_ge hv)

theorem count_middle (h : limit j 117436 4194304 n) : (zeros (actual j) middle).encard ≤ n :=
  (encard_le_encard (show zeros (actual j) middle ⊆ zeros (actual j) (strip 117436 4194304) from
    fun _ hf => ⟨full_span hf.1,hf.2⟩)).trans h

end
end Low77.Arc

namespace Center77.Upper
open Set Quartic77.Fixed Low77
noncomputable section

theorem count_from_middle (j : Bool) (hb : (zeros (actual j) Exact.middle).encard ≤ 7) :
    {h ∈ Scalar.launch | ret j h = h}.encard ≤ 21 := by
  let f := fun h => Chart.T-h
  let U := zeros (actual j) (domain ∩ Iic g4)
  let V := zeros (actual j) Exact.middle
  let W := zeros (disp j) (Scalar.launch ∩ Iic (9/10000))
  have hs : zeros (disp j) Scalar.launch ⊆ W ∪ (f '' (V ∪ U)) := by
    rintro h ⟨hl,hz⟩
    rcases le_total h (9/10000) with hh|hh
    · exact .inl ⟨⟨hl,hh⟩,hz⟩
    have he : f (f h) = h := sub_sub_cancel _ _
    have hu : f h ∈ domain := by change f (f h) ∈ Scalar.launch;rw [he];exact hl
    have hv : actual j (f h) = 0 := by change disp j (f (f h)) = 0;rw [he,hz]
    refine .inr ⟨f h,?_,he⟩
    rcases le_total g4 (f h) with hr|hr
    · exact .inl ⟨⟨hr,sub_le_sub_left hh _⟩,hv⟩
    · exact .inr ⟨⟨hu,hr⟩,hv⟩
  have hw : (f '' (V ∪ U)).encard ≤ 11 := (encard_image_le _ _).trans (bound_union hb (low_count j))
  rw [←genuine_zeros j]
  exact (encard_le_encard hs).trans (bound_union (wide_count j) hw)

end
end Center77.Upper
