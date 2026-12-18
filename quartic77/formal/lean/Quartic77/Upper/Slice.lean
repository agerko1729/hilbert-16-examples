import Quartic77.Upper.Axes
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! Counting regular crossings by the ranks of roots on a slice. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
variable (l : Loop) {s a b c : ℝ} {p : Polynomial ℝ}

def slice (a : ℝ) (p : Polynomial ℝ) : Prop :=
  ∀ t, (l.z t).1 = a → ∃ β : ℝ, 0 < β ∧ p.eval (l.z t).2 = β*(l.V t).1

theorem has_root (h : l.slice a p) (hb : (a,b) ∈ range l.z) (hc : (a,c) ∈ range l.z)
    (hl : b < c) (h₁ : p.eval b ≠ 0) (h₂ : p.eval c ≠ 0) :
    ∃ v ∈ Ioo b c, p.eval v = 0 := by
  by_contra! hn
  have hh (x : ℝ) (hx : x ∈ Icc b c) : p.eval x ≠ 0 := by
    rcases hx.1.eq_or_lt with h'|h'
    · rwa [←h']
    rcases hx.2.eq_or_lt with h''|h''
    · rwa [h'']
    exact hn x ⟨h',h''⟩
  apply l.between (s:=p.eval b) hl hb hc
  intro t ht hj
  obtain ⟨β,hβ,he⟩ := h t ht
  have hc' : Continuous (fun y => p.eval b * p.eval y) := continuous_const.mul p.continuous
  have hpos : 0 < p.eval b * p.eval (l.z t).2 := by
    by_contra! hd
    obtain ⟨u,hu,hu'⟩ := isPreconnected_Icc.intermediate_value hj
      (left_mem_Icc.mpr hl.le) hc'.continuousOn ⟨hd,mul_self_nonneg _⟩
    exact mul_ne_zero h₁ (hh u hu) hu'
  rw [he,mul_left_comm] at hpos
  exact pos_of_mul_pos_right hpos hβ.le

def rank (p : Polynomial ℝ) (b : ℝ) := (p.roots.toFinset.filter (· < b)).card
theorem rank_le (p : Polynomial ℝ) (b : ℝ) : rank p b ≤ p.natDegree :=
  (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans p.card_roots')

theorem rank_lt (h : l.slice a p) (hb : (a,b) ∈ range l.z) (hc : (a,c) ∈ range l.z)
    (hl : b < c) (h₁ : p.eval b ≠ 0) (h₂ : p.eval c ≠ 0) : rank p b < rank p c := by
  obtain ⟨v,hv,he⟩ := l.has_root h hb hc hl h₁ h₂
  have pn : p ≠ 0 := fun he => h₁ (by simp [he])
  have hm : v ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots pn).mpr he)
  apply Finset.card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro u hu
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hx,hy.trans hl⟩
  · intro he
    have hy : v ∈ p.roots.toFinset.filter (· < b) := by rw [he];exact Finset.mem_filter.mpr ⟨hm,hv.2⟩
    exact hv.1.not_gt (Finset.mem_filter.mp hy).2

/-- The endpoints of a traversal are omitted so a crossing is never counted twice. -/
def few (T : ℝ) (x w : ℝ → ℝ) (k : ℕ) :=
  ∀ (a : ℝ) (S : Finset ℝ), (∀ t ∈ S, t ∈ Ioo 0 T ∧ x t = a ∧ w t ≠ 0) → S.card ≤ k

theorem few_of_slice {k : ℕ}
    (h : ∀ a, ∃ p : Polynomial ℝ, l.slice a p ∧ p.natDegree < k) :
    few l.T (fun t => (l.z t).1) (fun t => (l.V t).1) k := by
  intro a S hs
  obtain ⟨p,hp,hk⟩ := h a
  let f := fun t => rank p (l.z t).2
  have hit {t : ℝ} (ht : t ∈ S) : (a,(l.z t).2) ∈ range l.z := ⟨t,Prod.ext (hs t ht).2.1 rfl⟩
  have nz {t : ℝ} (ht : t ∈ S) : p.eval (l.z t).2 ≠ 0 := by
    obtain ⟨β,hβ,he⟩ := hp t (hs t ht).2.1
    rw [he];exact mul_ne_zero hβ.ne' (hs t ht).2.2
  have mem {t : ℝ} (ht : t ∈ S) : t ∈ Ico 0 (0+l.T) := by
    rw [zero_add];exact Ioo_subset_Ico_self (hs t ht).1
  have hi : InjOn f (S : Set ℝ) := by
    intro t ht u hu he
    apply l.injective 0 (mem ht) (mem hu)
    apply Prod.ext ((hs t ht).2.1.trans (hs u hu).2.1.symm)
    rcases lt_trichotomy (l.z t).2 (l.z u).2 with hg|hg|hg
    · exact ((l.rank_lt hp (hit ht) (hit hu) hg (nz ht) (nz hu)).ne he).elim
    · exact hg
    · exact ((l.rank_lt hp (hit hu) (hit ht) hg (nz hu) (nz ht)).ne he.symm).elim
  have hj : MapsTo f (S : Set ℝ) (Finset.range k : Set ℕ) :=
    fun t _ => Finset.mem_range.mpr ((rank_le p (l.z t).2).trans_lt hk)
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hj hi
end Loop

end
end Quartic77.Upper
