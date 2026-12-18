import Quartic77.Flow.Join
import Quartic77.Macro.LOTest

/-! # Transfer from log height to the positive section deficit -/
namespace Low77
open Quartic77.Fixed Quartic77.Return Set
noncomputable section

theorem inverse_tiny : 1 / Center77.G < 1 := by
  rw [div_lt_one Center77.G_pos]
  linarith only [Center77.G_ten]

theorem test_inv (h : ℝ) : Center77.Nominal.test h = test (Chart.T-h) := by
  rw [test,sub_sub_cancel]

theorem test_inv_der (h : ℝ) (hf : Good (Chart.T-h)) :
    |deriv Center77.Nominal.test h| = |deriv test (Chart.T-h)| := by
  have hd := hf.test_has.differentiableAt.hasDerivAt.comp h
    ((hasDerivAt_id' h).const_sub Chart.T)
  change HasDerivAt (fun x => test (Chart.T-x)) _ _ at hd
  rw [← funext test_inv] at hd
  rw [hd.deriv,mul_neg,mul_one,abs_neg]

structure HeightPair (l r : ℝ) : Prop where
  width : l < r
  good : ∀ F ∈ Icc l r, Good F
  signs : test l * test r < 0
  left : 1 / Center77.G < |test l|
  right : 1 / Center77.G < |test r|
  slope : ∀ F ∈ Ioo l r, |test F| ≤ 1 / Center77.G → 1 / Center77.G < |deriv test F|

namespace HeightPair

variable {l r : ℝ}

theorem up (w : l < r) (g : ∀ F ∈ Icc l r, Good F)
    (h₁ : test l ≤ -1) (h₂ : 1 ≤ test r)
    (hs : ∀ F ∈ Icc l r, |test F| ≤ 1 → 1 ≤ deriv test F) : HeightPair l r := by
  have h₃ : test l < 0 := by linarith only [h₁]
  have h₄ : 0 < test r := by linarith only [h₂]
  refine ⟨w,g,mul_neg_of_neg_of_pos h₃ h₄,?_,?_,?_⟩
  · rw [abs_of_neg h₃]; linarith only [h₁,inverse_tiny]
  · rw [abs_of_pos h₄]; exact inverse_tiny.trans_le h₂
  · intro F h ht
    exact (inverse_tiny.trans_le (hs F (Ioo_subset_Icc_self h) (ht.trans inverse_tiny.le))).trans_le
      (le_abs_self _)

theorem down (w : l < r) (g : ∀ F ∈ Icc l r, Good F)
    (h₁ : 1 ≤ test l) (h₂ : test r ≤ -1)
    (hs : ∀ F ∈ Icc l r, |test F| ≤ 1 → deriv test F ≤ -1) : HeightPair l r := by
  have h₃ : 0 < test l := by linarith only [h₁]
  have h₄ : test r < 0 := by linarith only [h₂]
  refine ⟨w,g,mul_neg_of_pos_of_neg h₃ h₄,?_,?_,?_⟩
  · rw [abs_of_pos h₃]; exact inverse_tiny.trans_le h₁
  · rw [abs_of_neg h₄]; linarith only [h₂,inverse_tiny]
  · intro F h ht
    linarith only [hs F (Ioo_subset_Icc_self h) (ht.trans inverse_tiny.le),inverse_tiny,
      neg_le_abs (deriv test F)]

def win (p : HeightPair l r) : Window := ⟨Chart.T-r,Chart.T-l,sub_lt_sub_left p.width _⟩

theorem signed {n : ℕ} {L R : Fin n → ℝ} (p : ∀ i, HeightPair (L i) (R i))
    (ho : ∀ i j, i < j → R i ≤ L j) :
    ∃ s : Center77.SignedWindows n, ∀ i, s.window i = (p i).win := by
  have apart (i j) (h : i < j) : Disjoint (p i).win.inside (p j).win.inside := by
    refine Set.disjoint_left.mpr (fun _ hu hv => ?_)
    exact (not_lt_of_ge (sub_le_sub_left (ho i j h) Chart.T)) (hu.1.trans hv.2)
  let s : Center77.SignedWindows n := {
    window := fun i => (p i).win
    inside := by
      intro i h hx
      change Chart.T - R i ≤ h ∧ h ≤ Chart.T - L i at hx
      have hf := (p i).good (Chart.T-h) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
      simpa only [sub_sub_cancel,Center77.Scalar.launch,mem_Ioo] using hf.range
    separate := by
      intro i j hn
      exact (lt_or_gt_of_ne hn).elim (apart i j) (fun h => (apart j i h).symm)
    signs := fun i => by rw [mul_comm]; exact (p i).signs
    left := fun i => (p i).right
    right := fun i => (p i).left
    simple := by
      intro i h hx ht
      change Chart.T - R i < h ∧ h < Chart.T - L i at hx
      have hf : Chart.T-h ∈ Ioo (L i) (R i) :=
        ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
      rw [test_inv] at ht
      rw [test_inv_der h ((p i).good _ (Ioo_subset_Icc_self hf))]
      exact (p i).slope _ hf ht }
  exact ⟨s,fun _ => rfl⟩

end HeightPair
end
end Low77
