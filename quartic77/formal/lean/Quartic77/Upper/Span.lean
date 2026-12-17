import Quartic77.Upper.Overlap

/-! Variation on regular pieces of a partition is bounded by slice multiplicity. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Variation
open MeasureTheory
variable {a b T : ℝ} {n : ℕ} {f w : ℝ → ℝ}

theorem regular (hab : a ≤ b) (hw : Continuous w)
    (hd : ∀ x, HasDerivAt f (w x) x) (hn : ∀ t ∈ Icc a b, w t ≠ 0) :
    (∫ t in a..b, |w t|) ≤ |f b - f a| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hw.intervalIntegrable (μ:=volume) a b)
  have hg : (∀ t ∈ Icc a b, 0 ≤ w t) ∨ (∀ t ∈ Icc a b, w t ≤ 0) := by
    by_contra! h
    obtain ⟨⟨t,ht,ht'⟩,⟨u,hu,hu'⟩⟩ := h
    obtain ⟨v,hv,hv'⟩ := isPreconnected_Icc.intermediate_value ht hu hw.continuousOn ⟨ht'.le,hu'.le⟩
    exact hn v hv hv'
  rcases hg with hg|hg
  · have eq : EqOn (fun t => |w t|) w (uIcc a b) := by
      rw [uIcc_of_le hab]; exact fun t ht => abs_of_nonneg (hg t ht)
    rw [intervalIntegral.integral_congr eq,he];exact le_abs_self _
  · have eq : EqOn (fun t => |w t|) (fun t => -w t) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact fun t ht => abs_of_nonpos (hg t ht)
    rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_neg,he];exact neg_le_abs _

theorem pieces (few : Loop.few T f w n) (hw : Continuous w) (hd : ∀ t, HasDerivAt f (w t) t)
    (P : ℕ → ℝ) (hp : Monotone P) (S : Finset ℕ) (hab : a ≤ b)
    (hval : ∀ t ∈ Icc 0 T, f t ∈ Icc a b)
    (hl : ∀ i ∈ S, 0 ≤ P i ∧ P (i+1) ≤ T ∧ ∀ u ∈ Icc (P i) (P (i+1)), w u ≠ 0) :
    ∑ i ∈ S, (∫ t in P i..P (i+1), |w t|) ≤ (b-a)*n := by
  classical
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have order (i : ℕ) : P i ≤ P (i+1) := hp (Nat.le_succ _)
  let A := fun i => min (f (P i)) (f (P (i+1)))
  let B := fun i => max (f (P i)) (f (P (i+1)))
  have uh (i : ℕ) (hi : i ∈ S) : a ≤ A i ∧ A i ≤ B i ∧ B i ≤ b := by
    obtain ⟨ha,hb,_⟩ := hl i hi
    have h₁ := hval _ ⟨ha,(order i).trans hb⟩
    have h₂ := hval _ ⟨ha.trans (order i),hb⟩
    exact ⟨le_min h₁.1 h₂.1,min_le_max,max_le h₁.2 h₂.2⟩
  have vn (r : ℝ) : (S.filter (fun i => r ∈ Ioo (A i) (B i))).card ≤ n := by
    apply crowded few P hp _ r
    intro i hi
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i hs
    have hh : r ∈ f '' Ioo (P i) (P (i+1)) := by
      unfold A B at hr
      rcases le_total (f (P i)) (f (P (i+1))) with ho|ho
      · rw [min_eq_left ho,max_eq_right ho] at hr
        exact intermediate_value_Ioo (order i) hf.continuousOn hr
      · rw [min_eq_right ho,max_eq_left ho] at hr
        exact intermediate_value_Ioo' (order i) hf.continuousOn hr
    obtain ⟨t,ht,he⟩ := hh
    exact ⟨t,ht,⟨h₁.trans_lt ht.1,ht.2.trans_le h₂⟩,he,h₃ _ (Ioo_subset_Icc_self ht)⟩
  refine le_trans ?_ (widths A B S hab uh vn)
  apply Finset.sum_le_sum
  intro i hi
  dsimp only [A,B]
  rw [max_sub_min_eq_abs]
  exact regular (order i) hw hd (hl i hi).2.2
end Variation

end
end Quartic77.Upper
