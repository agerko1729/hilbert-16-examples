import Quartic75.Exterior.EANominal
import Quartic75.LateSlope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Windows for the displacement of each annular return -/

noncomputable section
namespace Annular75
open Quartic75 Set
set_option autoImplicit false

structure WindowData (b : Bool) (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  sign : Fin n → ℝ
  abs_sign : ∀ j, |sign j| = 1
  windows : ∀ j, 57/10+1/10^6 < lo j ∧ lo j < hi j ∧ hi j < Annular75.hi b-1/10^6
  separated : ∀ {j k}, j < k → hi j < lo k
  left : ∀ j, sign j * Nominal.test b (lo j) < -(1/G)
  right : ∀ j, 1/G < sign j * Nominal.test b (hi j)
  slope : ∀ j h, h ∈ Icc (lo j) (hi j) → 1/G < |deriv (Nominal.test b) h|

namespace WindowData
variable {n : ℕ} {b : Bool} (W : WindowData b n)

theorem launch {j : Fin n} {h : ℝ} (hh : h ∈ Icc (W.lo j) (W.hi j)) :
    h ∈ Scalar.launch b :=
  ⟨(W.windows j).1.trans_le hh.1,hh.2.trans_lt (W.windows j).2.2⟩

private theorem signed_error (j : Fin n) {x y : ℝ} (h : |x-y| ≤ 1/G) :
    -(1/G) ≤ W.sign j*x - W.sign j*y ∧ W.sign j*x - W.sign j*y ≤ 1/G := by
  rw [← abs_le, ← mul_sub, abs_mul, W.abs_sign, one_mul]
  exact h

theorem stable_window {D : ℝ → ℝ} (hd : ∀ h ∈ Scalar.launch b, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Scalar.launch b, |D h - Nominal.test b h| ≤ 1/G)
    (h₁ : ∀ h ∈ Scalar.launch b, |deriv D h - deriv (Nominal.test b) h| ≤ 1/G)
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
open Filter
open scoped Topology

namespace Scalar
variable {b : Bool} {n : ℕ} {H : Bool → ℝ → ℝ → ℝ}

/-- The unique fixed point in a prescribed closed window. -/
structure Fixed (W : WindowData b n) (H : Bool → ℝ → ℝ → ℝ) (j : Fin n) (x : ℝ) : Prop where
  window : x ∈ Ioo (W.lo j) (W.hi j)
  fixed : ret H x = x
  strict : HasStrictDerivAt (ret H) (deriv (ret H) x) x
  pos : 0 < deriv (ret H) x
  ne : deriv (ret H) x ≠ 1
  unique : ∀ y ∈ Icc (W.lo j) (W.hi j), ret H y = y → y = x

theorem Fixed.mem {W : WindowData b n} {j : Fin n} {x : ℝ} (hx : Fixed W H j x) : x ∈ launch b :=
  W.launch (Ioo_subset_Icc_self hx.window)

theorem fixed_points (W : WindowData b n) (C : Bounds b H) (he : ∀ x ∈ launch b, nominal H x = Nominal.test b x) :
    ∃ q : Fin n → ℝ, Function.Injective q ∧ ∀ j, Fixed W H j (q j) := by
  have hd (x) (hx : x ∈ launch b) := (disp_smooth C hx).differentiableAt_one
  have h₀ (x) (hx : x ∈ launch b) : |disp H x - Nominal.test b x| ≤ 1/G := by
    rw [← he x hx]
    exact value_error_le C hx
  have h₁ (x) (hx : x ∈ launch b) : |deriv (disp H) x - deriv (Nominal.test b) x| ≤ 1/G := by
    have hn : nominal H =ᶠ[𝓝 x] Nominal.test b := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) he
    rw [← hn.deriv_eq]
    exact slope_error_le C hx
  choose q hw hz hs hu using W.stable_window hd h₀ h₁
  have ha : StrictMono q := fun j k hjk => (hw j).2.trans ((W.separated hjk).trans (hw k).1)
  refine ⟨q,ha.injective,?_⟩
  intro j
  have hm : q j ∈ launch b := W.launch (Ioo_subset_Icc_self (hw j))
  have hq : ret H (q j) = q j := by
    have h := (div_eq_iff Center75.rho_pos.ne').mp (hz j)
    exact sub_eq_zero.mp (h.trans (zero_mul _))
  refine ⟨hw j,hq,(ret_smooth C hm).hasStrictDerivAt (by norm_num),ret_pos C hm,?_,?_⟩
  · intro hz'
    apply hs j
    rw [(disp_deriv C hm).deriv, ← (ret_deriv C hm).deriv,hz',sub_self,zero_div]
  · intro x hx he'
    apply hu j x hx
    rw [disp,he',sub_self,zero_div]

end Scalar

#print axioms Scalar.fixed_points
end Annular75
end




