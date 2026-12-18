import Quartic77.Upper.Chord.LowPositive

/-! # At most four divided returns below the fourth threshold -/
namespace Center77.Upper
open Set Low77 Low77.Exact
noncomputable section

variable {A B C : Set ℝ} {n m k : ℕ∞}

theorem bound_union (h : A.encard ≤ n) (g : B.encard ≤ m) : (A ∪ B).encard ≤ n+m :=
  (encard_union_le _ _).trans (add_le_add h g)

theorem low_locate (j : Bool) {F : ℝ} (hu : F ∈ domain) (he : F ≤ g4) (hz : actual j F = 0) :
    F ∈ Icc (-30) (-10) ∨ F ∈ Icc (-10) (-5) ∨ F ∈ Icc f3 g3 ∨ F ∈ Icc f4 g4 := by
  obtain ⟨hl,hr⟩ := abs_le.mp ((at_height j).small hu hz)
  rcases le_total F (-30) with h|h
  · linarith only [hl,Far.negative ⟨hu,h⟩,inverse_tiny]
  rcases le_total F (-10) with i|i
  · exact .inl ⟨h,i⟩
  rcases le_total F (-5) with h|h
  · exact .inr (.inl ⟨i,h⟩)
  rcases le_total F f3 with i|i
  · linarith only [hl,low_negative h i,inverse_tiny]
  rcases le_total F g3 with h|h
  · exact .inr (.inr (.inl ⟨i,h⟩))
  rcases le_total F f4 with i|i
  · linarith only [hr,low_positive h i,inverse_tiny]
  exact .inr (.inr (.inr ⟨i,he⟩))

theorem low_count (j : Bool) : (zeros (actual j) (domain ∩ Iic g4)).encard ≤ 4 := by
  let Z := zeros (actual j)
  have hs : Z (domain ∩ Iic g4) ⊆ Z (Icc (-30) (-10)) ∪
      (Z (Icc (-10) (-5)) ∪ (Z (Icc f3 g3) ∪ Z (Icc f4 g4))) := by
    rintro F ⟨⟨ha,hb⟩,hc⟩
    rcases low_locate j ha hb hc with h|h|h|h
    · exact .inl ⟨h,hc⟩
    · exact .inr (.inl ⟨h,hc⟩)
    · exact .inr (.inr (.inl ⟨h,hc⟩))
    · exact .inr (.inr (.inr ⟨h,hc⟩))
  have h₁ := encard_le_one_iff_subsingleton.mpr (first_unique j)
  have h₂ := encard_le_one_iff_subsingleton.mpr (second_unique j)
  have h₃ := encard_le_one_iff_subsingleton.mpr (third_unique j)
  have h₄ := encard_le_one_iff_subsingleton.mpr (fourth_unique j)
  exact (encard_le_encard hs).trans (bound_union h₁ (bound_union h₂ (bound_union h₃ h₄)))

end
end Center77.Upper
