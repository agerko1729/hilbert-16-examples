import Quartic77.Upper.Slice

/-! Total width of finitely many intervals with bounded overlap. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Variation
open MeasureTheory
variable {a b : ℝ} {n : ℕ}

def mark (x y h : ℝ) : ℝ → ℝ := (Ioo x y).indicator (fun _ => h)

theorem imark (x y h : ℝ) : Integrable (mark x y h) volume := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem vmark (h : ℝ) (hle : a ≤ b) : ∫ t, mark a b h t = (b-a)*h := by
  rw [mark,integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo_of_le hle,smul_eq_mul]

theorem widths (A B : ℕ → ℝ) (S : Finset ℕ) (hab : a ≤ b)
    (h : ∀ i ∈ S, a ≤ A i ∧ A i ≤ B i ∧ B i ≤ b)
    (hn : ∀ x : ℝ, (S.filter (fun i => x ∈ Ioo (A i) (B i))).card ≤ n) :
    ∑ i ∈ S, (B i - A i) ≤ (b-a)*n := by
  classical
  let g := fun i => mark (A i) (B i) 1
  have ig (i : ℕ) : Integrable (g i) volume := imark _ _ _
  have hd : (fun x => ∑ i ∈ S, g i x) ≤ mark a b n := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · rw [mark,indicator_of_mem hx]
      simp only [g,mark,indicator_apply,Finset.sum_boole]
      exact_mod_cast hn x
    · rw [mark,indicator_of_notMem hx]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      have hy : x ∉ Ioo (A i) (B i) :=
        fun hu => hx ⟨(h i hi).1.trans_lt hu.1,hu.2.trans_le (h i hi).2.2⟩
      exact indicator_of_notMem hy _
  have hh := integral_mono (integrable_finsetSum S (fun i _ => ig i)) (imark a b _) hd
  rw [integral_finsetSum S (fun i _ => ig i),vmark _ hab] at hh
  refine le_trans ?_ hh
  exact Finset.sum_le_sum (fun i hi => by dsimp only [g];rw [vmark _ (h i hi).2.1,mul_one])

theorem crowded {T : ℝ} {f w : ℝ → ℝ} (few : Loop.few T f w n)
    (P : ℕ → ℝ) (hp : Monotone P) (S : Finset ℕ) (r : ℝ)
    (hm : ∀ i ∈ S, ∃ t ∈ Ioo (P i) (P (i+1)), t ∈ Ioo 0 T ∧ f t = r ∧ w t ≠ 0) :
    S.card ≤ n := by
  classical
  let g := fun i => if h : i ∈ S then (hm i h).choose else 0
  have hg (i : ℕ) (hi : i ∈ S) : g i ∈ Ioo (P i) (P (i+1)) ∧
      g i ∈ Ioo 0 T ∧ f (g i) = r ∧ w (g i) ≠ 0 := by
    simp only [g,dif_pos hi]
    exact (hm i hi).choose_spec
  have he : StrictMonoOn g (S : Set ℕ) := by
    intro i hi j hj h
    exact (hg i hi).1.2.trans ((hp (Nat.succ_le_of_lt h)).trans_lt (hg j hj).1.1)
  rw [←Finset.card_image_of_injOn he.injOn]
  apply few r
  intro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  exact (hg i hi).2
end Variation

end
end Quartic77.Upper
