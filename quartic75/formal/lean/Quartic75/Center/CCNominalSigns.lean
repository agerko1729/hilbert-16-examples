import Quartic75.Center.CCNominalContacts
import Quartic75.LateSlope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Windows for the displacement of either central return -/

noncomputable section
namespace Center75
open Quartic75 Set
set_option autoImplicit false

structure WindowData (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  sign : Fin n → ℝ
  abs_sign : ∀ j, |sign j| = 1
  windows : ∀ j, 2/1000 < lo j ∧ lo j < hi j ∧ hi j < 51
  separated : ∀ {j k}, j < k → hi j < lo k
  left : ∀ j, sign j * Nominal.test (lo j) < -(1/G)
  right : ∀ j, 1/G < sign j * Nominal.test (hi j)
  slope : ∀ j h, h ∈ Icc (lo j) (hi j) → 1/G < |deriv Nominal.test h|

namespace WindowData
variable {n : ℕ} (W : WindowData n)

theorem launch {j : Fin n} {h : ℝ} (hh : h ∈ Icc (W.lo j) (W.hi j)) :
    h ∈ Ioo (2/1000:ℝ) 51 :=
  ⟨(W.windows j).1.trans_le hh.1,hh.2.trans_lt (W.windows j).2.2⟩

private theorem signed_error (j : Fin n) {x y : ℝ} (h : |x-y| ≤ 1/G) :
    -(1/G) ≤ W.sign j*x - W.sign j*y ∧ W.sign j*x - W.sign j*y ≤ 1/G := by
  rw [← abs_le, ← mul_sub, abs_mul, W.abs_sign, one_mul]
  exact h

theorem stable_window {D : ℝ → ℝ} (hd : ∀ h ∈ Ioo (2/1000:ℝ) 51, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Ioo (2/1000:ℝ) 51, |D h - Nominal.test h| ≤ 1/G)
    (h₁ : ∀ h ∈ Ioo (2/1000:ℝ) 51, |deriv D h - deriv Nominal.test h| ≤ 1/G)
    (j : Fin n) :
    ∃ h ∈ Ioo (W.lo j) (W.hi j), D h = 0 ∧ deriv D h ≠ 0 ∧
      ∀ x ∈ Icc (W.lo j) (W.hi j), D x = 0 → x = h := by
  have hm := (W.windows j).2.1
  have hleft := W.signed_error j (h₀ _ (W.launch ⟨le_rfl,hm.le⟩))
  have hright := W.signed_error j (h₀ _ (W.launch ⟨hm.le,le_rfl⟩))
  have hl : W.sign j * D (W.lo j) < 0 := by linarith only [W.left j,hleft.2]
  have hr : 0 < W.sign j * D (W.hi j) := by linarith only [W.right j,hright.1]
  have hn (h) (hh : h ∈ Icc (W.lo j) (W.hi j)) : deriv D h ≠ 0 := by
    intro hz
    have he := h₁ h (W.launch hh)
    rw [hz,zero_sub,abs_neg] at he
    exact he.not_gt (W.slope j h hh)
  have hc : ContinuousOn D (Icc (W.lo j) (W.hi j)) :=
    fun h hh => (hd h (W.launch hh)).continuousAt.continuousWithinAt
  have diff {u v : ℝ} (hu : u ∈ Icc (W.lo j) (W.hi j)) (hv : v ∈ Icc (W.lo j) (W.hi j))
      (hlt : u < v) : D u ≠ D v := by
    intro he
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨x,hx,hz⟩ := exists_deriv_eq_zero hlt (hc.mono sub) he
    exact hn x (sub (Ioo_subset_Icc_self hx)) hz
  obtain ⟨h,hh,he⟩ := Exterior.exists_zero hm hc hl hr
  have hh' := Ioo_subset_Icc_self hh
  refine ⟨h,hh,he,hn h hh',?_⟩
  intro x hx hz
  rcases lt_trichotomy x h with hlt|eq|hlt
  · exact ((diff hx hh' hlt) (hz.trans he.symm)).elim
  · exact eq
  · exact ((diff hh' hx hlt) (he.trans hz.symm)).elim

#print axioms stable_window
end WindowData
end Center75


