import Quartic77.Return
import Quartic75.DynamicsGeometry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting images in seven families

The family sizes are 21 lower and 21 upper clipped central intervals,
8 lower and 1 upper peak intervals, 3 lower and 3 upper annular
intervals, and 20 intervals on the family of whole central ovals.

The proof applies to any locally Lipschitz field. Its inputs describe
transversal solution segments, disjoint open intervals on each section
and scalar tests on their closures. There is no assumption that the
field already has periodic trajectories. Distinctness is for images
in the plane.
-/

namespace Quartic77.Count

open Set Quartic75.Dynamics Quartic77.Return
open scoped BigOperators

noncomputable section

variable {v : Plane → Plane} {ι : Type*} [Fintype ι]
    {U : ι → Set ℝ} {P : ι → ℝ → ℝ}

/-- Adjacent intervals may share their boundary. The actual first-hit
segments need only be given on the interiors. -/
structure Brackets (U : ι → Set ℝ) (P : ι → ℝ → ℝ) (n : ι → ℕ) where
  window : ∀ i, Fin (n i) → Window
  inside : ∀ i k, (window i k).inside ⊆ U i
  separate : ∀ i j k, j ≠ k →
    Disjoint (window i j).inside (window i k).inside
  crossing : ∀ i k, Crossing (window i k) (P i)

/-- A sufficient ordering test for within-section separation. -/
theorem separate_of_ordered {m : ℕ} (w : Fin m → Window)
    (h : ∀ i j, i < j → (w i).right ≤ (w j).left)
    (i j : Fin m) (hne : i ≠ j) : Disjoint (w i).inside (w j).inside := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (hx.2.trans_le (h i j hl)).asymm hy.1
  · exact (hy.2.trans_le (h j i hl)).asymm hx.1

/-- An arbitrary finite system of families. The dynamical conclusion
includes isolation of each periodic orbit. -/
theorem count_brackets {n : ι → ℕ} (hv : LocallyLipschitz v)
    (B : ∀ i, Band v (U i) (P i))
    (a : Brackets U P n) (hs : Separated B) :
    ((∑ i, n i : ℕ) : ℕ∞) ≤ (hyperbolicCycles v).encard := by
  classical
  have he (i : ι) (k : Fin (n i)) := (a.crossing i k).fixed
  choose x hx hf hd using he
  let f : (Σ i, Fin (n i)) → ι × ℝ := fun z ↦ (z.1,x z.1 z.2)
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨l,k⟩ h
    change (i, x i j) = (l, x l k) at h
    obtain ⟨eq,ex⟩ := Prod.mk.inj h
    subst l
    have hjk : j = k := by
      by_contra hn
      exact Set.disjoint_left.mp (a.separate i j k hn) (hx i j) (ex.symm ▸ hx i k)
    subst k
    rfl
  let E := (Fintype.equivFin (Σ i, Fin (n i))).symm
  have hM (k : Fin (Fintype.card (Σ i, Fin (n i)))) :
      (f (E k)).2 ∈ U (f (E k)).1 ∧ P (f (E k)).1 (f (E k)).2 = (f (E k)).2 ∧
      ∃ d : ℝ, HasStrictDerivAt (P (f (E k)).1) d (f (E k)).2 ∧ 0 < d ∧ d ≠ 1 := by
    exact ⟨a.inside _ _ (hx _ _), hf _ _, hd _ _⟩
  have h := count_n_marks hv B (f ∘ E) (hi.comp E.injective) hM hs
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

def size (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 21
  | 1 => 21
  | 2 => 8
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | _ => 20

theorem size_sum : ∑ i, size i = 77 := by
  simp [Fin.sum_univ_succ, size]

/-- The named seven sections are enough for the count once the return
and geometric estimates have been proved for a concrete field. -/
structure ReturnData (v : Plane → Plane) where
  U : Fin 7 → Set ℝ
  P : Fin 7 → ℝ → ℝ
  band : ∀ i, Band v (U i) (P i)
  brackets : Brackets U P size
  K : Plane → ℝ
  L : Plane → ℝ
  E : Plane → ℝ
  split : ℝ
  cutoff : ℝ
  geometry : Geometry band K L E split cutoff

theorem seventy_seven (hv : LocallyLipschitz v) (data : ReturnData v) :
    (77 : ℕ∞) ≤ (hyperbolicCycles v).encard := by
  have h := count_brackets hv data.band data.brackets data.geometry.separated
  simpa only [size_sum, Nat.cast_ofNat] using h

end
end Quartic77.Count
