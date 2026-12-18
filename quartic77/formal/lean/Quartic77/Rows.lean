import Quartic77.Count

/-! # Combining disjoint groups of brackets on one section -/

namespace Quartic77.Count

open Set Quartic77.Return
noncomputable section

structure Row (U : Set ℝ) (P : ℝ → ℝ) (n : ℕ) where
  window : Fin n → Window
  inside : ∀ k, (window k).inside ⊆ U
  separate : ∀ j k, j ≠ k → Disjoint (window j).inside (window k).inside
  crossing : ∀ k, Crossing (window k) P

namespace Row

variable {U : Set ℝ} {P : ℝ → ℝ} {n m : ℕ}

def join (a : Row U P n) (b : Row U P m)
    (h : ∀ i j, Disjoint (a.window i).inside (b.window j).inside) : Row U P (n+m) := by
  let f : Fin n ⊕ Fin m → Window := Sum.elim a.window b.window
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  have hs (i j : Fin n ⊕ Fin m) (hn : i ≠ j) : Disjoint (f i).inside (f j).inside := by
    rcases i with i | i <;> rcases j with j | j
    · exact a.separate i j (fun he => hn (congrArg Sum.inl he))
    · exact h i j
    · exact (h j i).symm
    · exact b.separate i j (fun he => hn (congrArg Sum.inr he))
  refine ⟨f ∘ e, ?_, fun i j hn => hs _ _ (e.injective.ne hn), ?_⟩
  · intro i
    change (f (e i)).inside ⊆ U
    cases e i with
    | inl k => exact a.inside k
    | inr k => exact b.inside k
  · intro i
    change Crossing (f (e i)) P
    cases e i with
    | inl k => exact a.crossing k
    | inr k => exact b.crossing k

theorem join_region {S : Set ℝ} (a : Row U P n) (b : Row U P m)
    (h : ∀ i j, Disjoint (a.window i).inside (b.window j).inside)
    (ha : ∀ i, (a.window i).inside ⊆ S) (hb : ∀ i, (b.window i).inside ⊆ S)
    (i : Fin (n+m)) : ((a.join b h).window i).inside ⊆ S := by
  change (Sum.elim a.window b.window (finSumFinEquiv.symm i)).inside ⊆ S
  cases finSumFinEquiv.symm i with
  | inl k => exact ha k
  | inr k => exact hb k

def rows {ι : Type*} {U : ι → Set ℝ} {P : ι → ℝ → ℝ} {n : ι → ℕ}
    (a : ∀ i, Row (U i) (P i) (n i)) : Brackets U P n :=
  ⟨fun i => (a i).window, fun i => (a i).inside,
    fun i => (a i).separate, fun i => (a i).crossing⟩

def seven {U : Fin 7 → Set ℝ} {P : Fin 7 → ℝ → ℝ}
    (a : Row (U 0) (P 0) 21) (b : Row (U 1) (P 1) 21)
    (c : Row (U 2) (P 2) 8) (d : Row (U 3) (P 3) 1)
    (e : Row (U 4) (P 4) 3) (f : Row (U 5) (P 5) 3)
    (g : Row (U 6) (P 6) 20) : Brackets U P size :=
  rows (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f
    (Fin.cons g (fun i => i.elim0))))))))

end Row
end
end Quartic77.Count
