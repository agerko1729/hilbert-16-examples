import Quartic75.Late
import Quartic75.LowSlope
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The 35 exterior roots through j = 3

A mark consists of a family label and the section coordinate F.
Two marks with the same coordinate may have different family labels.
Orbit separation in the plane requires additional geometric data.
-/

namespace Quartic75.Exterior
open Set

/-- Join disjoint collections of marked zeros. -/
theorem combine {α : Type*} {a b : ℕ} {P Q R : α → Prop}
    (h₁ : ∃ f : Fin a → α, Function.Injective f ∧ ∀ k, P (f k))
    (h₂ : ∃ g : Fin b → α, Function.Injective g ∧ ∀ k, Q (g k))
    (hsep : ∀ z, P z → Q z → False)
    (hpr : ∀ z, P z → R z) (hqr : ∀ z, Q z → R z) :
    ∃ t : Fin (a+b) → α, Function.Injective t ∧ ∀ k, R (t k) := by
  obtain ⟨f,hf,hp⟩ := h₁
  obtain ⟨g,hg,hq⟩ := h₂
  let t := Sum.elim f g
  have hne (j k) : f j ≠ g k := by
    intro he
    exact hsep (g k) (he ▸ hp j) (hq k)
  have hinj : Function.Injective t := by
    rintro (j|j) (k|k) he
    · exact congrArg Sum.inl (hf he)
    · exact (hne j k he).elim
    · exact (hne k j he.symm).elim
    · exact congrArg Sum.inr (hg he)
  have hr : ∀ k, R (t k) := by
    rintro (j|k)
    · exact hpr _ (hp j)
    · exact hqr _ (hq k)
  let e : Fin (a+b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  exact ⟨t ∘ e, hinj.comp e.injective, fun k => hr (e k)⟩

noncomputable section

def lowBand : Set (Fin 6 × ℝ) :=
  {z | ∃ k, z.1 = Low.family k ∧ z.2 ∈ Ioo (Low.left k) (Low.right k)}

def lateBand (m C : ℝ) : Set (Fin 6 × ℝ) :=
  {z | ∃ k, z.1 = Late.family k ∧ z.2 ∈ Ioo (Late.left m C k) (Late.right m C k)}

def band35 (m C : ℝ) : Set (Fin 6 × ℝ) := lowBand ∪ lateBand m C

variable {m C δ : ℝ} {D I : Fin 6 → ℝ → ℝ}

theorem low_before {z : Fin 6 × ℝ} (h : z ∈ lowBand) : z.2 < Real.log (72/100) := by
  obtain ⟨k,_,hx⟩ := h
  exact hx.2.trans (Low.order k).2

theorem late_after (hm : 0 < m) (h0 : m * Real.log (72/100) + C ≤ -85)
    {z : Fin 6 × ℝ} (h : z ∈ lateBand m C) : Real.log (72/100) < z.2 := by
  obtain ⟨k,_,hx⟩ := h
  exact (Late.above hm h0 k).trans hx.1

theorem before_chords (hm : 0 < m) (h0 : m * Real.log (72/100) + C ≤ -85)
    {z : Fin 6 × ℝ} (h : z ∈ band35 m C) : m * z.2 + C < 3 := by
  rcases h with hl | ⟨k,_,hx⟩
  · have hu := mul_lt_mul_of_pos_left (low_before hl) hm
    linarith only [h0, hu]
  · have hu := hx.2.trans (Late.bracket hm k).2.2
    have ht := (Late.table k).2.2.2
    have hr : Late.upper k ≤ 3000 := by split at ht <;> omega
    have hR : (Late.upper k : ℝ) ≤ 3000 := by exact_mod_cast hr
    have he := (lt_div_iff₀ hm).1 hu
    linarith only [he, hR]

theorem simple_roots_35 (h₁ : ∀ k, Low.Bounds m δ (I (Low.family k)) (D (Low.family k)) k)
    (h₂ : Late.Estimates m C δ D I) :
    ∃ f : Fin 35 → Fin 6 × ℝ, Function.Injective f ∧ ∀ k,
      f k ∈ band35 m C ∧ D (f k).1 (f k).2 = 0 ∧ deriv (D (f k).1) (f k).2 ≠ 0 := by
  have hm : 1 ≤ m := by linarith only [h₂.large]
  have hδ : δ < 1/10^14 := h₂.small.trans (by norm_num [Late.valueMargin])
  let S := fun z : Fin 6 × ℝ => D z.1 z.2 = 0 ∧ deriv (D z.1) z.2 ≠ 0
  apply combine (a := 18) (b := 17)
    (P := fun z => z ∈ lowBand ∧ S z) (Q := fun z => z ∈ lateBand m C ∧ S z)
    (R := fun z => z ∈ band35 m C ∧ S z)
  · obtain ⟨x,hi,hx⟩ := Low.simple_roots hm hδ h₁
    exact ⟨fun k => (Low.family k, x k), hi, fun k => ⟨⟨k,rfl,(hx k).1⟩,(hx k).2.2⟩⟩
  · obtain ⟨x,hi,hx⟩ := Late.simple_roots h₂
    exact ⟨fun k => (Late.family k, x k), hi, fun k => ⟨⟨k,rfl,(hx k).1⟩,(hx k).2.2⟩⟩
  · intro z hl hr
    exact (low_before hl.1).asymm (late_after (zero_lt_one.trans_le hm) h₂.start hr.1)
  · exact fun _ h => ⟨Or.inl h.1, h.2⟩
  · exact fun _ h => ⟨Or.inr h.1, h.2⟩

end
end Quartic75.Exterior
