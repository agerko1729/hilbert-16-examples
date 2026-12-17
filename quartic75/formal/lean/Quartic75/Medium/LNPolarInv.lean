import Quartic75.Medium.LNPolarBase
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Inversion of the deficit on the angular chart -/
namespace Mid75.Polar
noncomputable section
open Set Function Filter
open scoped Topology
set_option autoImplicit false

local notation "J" => Icc (1/100:ℝ) 19
local notation "J'" => Ioo (1/100:ℝ) 19
local notation "H" => Ioo (1/1000:ℝ) 40

structure Data (b : Bool) : Prop where
  smooth : ∀ {s r}, r ∈ J → ContDiffAt ℝ 2 (uncurry (A b)) (s,r)
  lower : ∀ {s r}, r ∈ J → 1/10^6 ≤ d2 (A b) s r
  bottom : ∀ s, A b s (1/100) < 1/1000
  top : ∀ s, 40 < A b s 19

namespace Data
variable {b : Bool} (W : Data b) {s h r : ℝ}
include W

theorem diff (hr : r ∈ J) : DifferentiableAt ℝ (A b s) r :=
  (d2_has ((W.smooth hr).differentiableAt (by norm_num))).differentiableAt

theorem distance {t : ℝ} (hr : r ∈ J) (ht : t ∈ J) :
    |r-t| ≤ 10^6 * |A b s r-A b s t| := by
  wlog h : t ≤ r generalizing r t
  · rw [abs_sub_comm r, abs_sub_comm (A b s r)]
    exact this ht hr (le_of_not_ge h)
  have K : Icc t r ⊆ J := Icc_subset_Icc ht.1 hr.2
  have hd : (1/10^6)*(r-t) ≤ A b s r - A b s t :=
    growth h (fun _ hx => W.diff (K hx)) (fun _ hx => W.lower (K hx))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hd,le_abs_self (A b s r - A b s t)]

theorem spec (hh : h ∈ H) : R b s h ∈ J' ∧ A b s (R b s h) = h := by
  unfold R
  apply Classical.epsilon_spec (p := fun r => r ∈ J' ∧ A b s r = h)
  have hc : ContinuousOn (A b s) J := fun _ hx => (W.diff hx).continuousAt.continuousWithinAt
  have h₁ := (W.bottom s).trans hh.1
  have h₂ := hh.2.trans (W.top s)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1/100:ℝ) ≤ 19) hc ⟨h₁.le,h₂.le⟩
  have hp : 1/100 < x := lt_of_le_of_ne hx.1 (fun e => by rw [e,he] at h₁; exact lt_irrefl _ h₁)
  have hq : x < 19 := lt_of_le_of_ne hx.2 (fun e => by rw [← e,he] at h₂; exact lt_irrefl _ h₂)
  exact ⟨x,⟨hp,hq⟩,he⟩

theorem unique (hh : h ∈ H) (hr : r ∈ J) (he : A b s r = h) : R b s h = r := by
  obtain ⟨ha,hb⟩ := W.spec (s := s) hh
  have hd := W.distance (s := s) (Ioo_subset_Icc_self ha) hr
  rw [he,hb,sub_self,abs_zero,mul_zero] at hd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))

theorem inv_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R b)) (s,h) := by
  let p := (s,h)
  let r := R b s h
  let f := fun x : (ℝ × ℝ) × ℝ => A b x.1.1 x.2 - x.1.2
  obtain ⟨hr,he⟩ := W.spec (s := s) hh
  have ha : ContDiffAt ℝ 1 (uncurry (A b)) (s,r) :=
    (W.smooth (Ioo_subset_Icc_self hr)).of_le (by norm_num)
  have hf : ContDiffAt ℝ 1 f (p,r) := by
    have hp : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) := by fun_prop
    exact (ha.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) hp).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p r)
    have hpos : 0 < d2 (A b) s r :=
      lt_of_lt_of_le (by norm_num) (W.lower (Ioo_subset_Icc_self hr))
    have hq := ((d2_has (ha.differentiableAt pn)).sub_const h).hasFDerivAt_equiv hpos.ne'
    exact ⟨_,hq.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = r := hf.implicitFunction_apply_self pn hinv
  have hgr : ∀ᶠ x in 𝓝 p, g x ∈ J' :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [eg]))
  have hgh : ∀ᶠ x in 𝓝 p, x.2 ∈ H :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hh)
  apply hg.congr_of_eventuallyEq
  filter_upwards [hgr,hgh,hf.eventually_apply_implicitFunction pn hinv] with x hx hxh ex
  apply W.unique hxh (Ioo_subset_Icc_self hx)
  change A b x.1 (g x) - x.2 = A b s (R b s h) - h at ex
  rw [he,sub_self] at ex
  exact sub_eq_zero.mp ex

/-- Differentiate the inverse along a path that may vary both coordinates. -/
theorem deriv_path {x y : ℝ → ℝ} {t x' y' : ℝ} (hh : y t ∈ H)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun z => R b (x z) (y z))
      ((y'-d1 (A b) (x t) (R b (x t) (y t))*x') / d2 (A b) (x t) (R b (x t) (y t))) t := by
  let u := fun z => R b (x z) (y z)
  have hu : DifferentiableAt ℝ u t :=
    (along ((W.inv_smooth hh).differentiableAt (by norm_num)) hx hy).differentiableAt
  have hr : u t ∈ J := Ioo_subset_Icc_self (W.spec hh).1
  have he : (fun z => A b (x z) (u z)) =ᶠ[𝓝 t] y :=
    (hy.continuousAt.eventually (isOpen_Ioo.mem_nhds hh)).mono (fun z hz => (W.spec hz).2)
  have hz := along ((W.smooth (s := x t) hr).differentiableAt (by norm_num)) hx hu.hasDerivAt
  have hval := hz.unique (hy.congr_of_eventuallyEq he)
  have hn : 0 < d2 (A b) (x t) (u t) := lt_of_lt_of_le (by norm_num) (W.lower hr)
  have hdu : deriv u t = (y'-d1 (A b) (x t) (u t)*x') / d2 (A b) (x t) (u t) := by
    apply (eq_div_iff hn.ne').mpr
    linarith only [hval]
  exact hdu ▸ hu.hasDerivAt

end Data

end
end Mid75.Polar
