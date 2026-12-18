import Quartic77.Flow.Windows

/-! # Joining disjoint collections of signed brackets -/
namespace Center77.SignedWindows
open Set Quartic77.Return
noncomputable section
variable {m n : ℕ}

def join (a : SignedWindows n) (b : SignedWindows m)
    (h : ∀ i j, Disjoint (a.window i).inside (b.window j).inside) :
    SignedWindows (n+m) := by
  let f : Fin n ⊕ Fin m → Window := Sum.elim a.window b.window
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  have hs (i j : Fin n ⊕ Fin m) (hn : i ≠ j) : Disjoint (f i).inside (f j).inside := by
    rcases i with i | i <;> rcases j with j | j
    · exact a.separate i j (fun he => hn (congrArg Sum.inl he))
    · exact h i j
    · exact (h j i).symm
    · exact b.separate i j (fun he => hn (congrArg Sum.inr he))
  refine ⟨f ∘ e, ?_, fun i j hn => hs _ _ (e.injective.ne hn), ?_, ?_, ?_, ?_⟩
  all_goals
    intro i
    simp only [Function.comp_apply]
    cases e i with
    | inl j => first | exact a.inside j | exact a.signs j | exact a.left j |
        exact a.right j | exact a.simple j
    | inr j => first | exact b.inside j | exact b.signs j | exact b.left j |
        exact b.right j | exact b.simple j

theorem all_join {P : Window → Prop} (a : SignedWindows n) (b : SignedWindows m)
    (h : ∀ i j, Disjoint (a.window i).inside (b.window j).inside)
    (ha : ∀ i, P (a.window i)) (hb : ∀ j, P (b.window j)) (i : Fin (n+m)) :
    P ((a.join b h).window i) := by
  change P (Sum.elim a.window b.window (finSumFinEquiv.symm i))
  cases finSumFinEquiv.symm i with
  | inl j => exact ha j
  | inr j => exact hb j

theorem apart {r : ℝ} (a : SignedWindows n) (b : SignedWindows m)
    (ha : ∀ i, (a.window i).right ≤ r) (hb : ∀ j, r ≤ (b.window j).left)
    (i : Fin n) (j : Fin m) : Disjoint (a.window i).inside (b.window j).inside := by
  refine Set.disjoint_left.mpr (fun _ hx hy => ?_)
  exact (not_lt_of_ge ((ha i).trans (hb j))) (hy.1.trans hx.2)

end
end Center77.SignedWindows
