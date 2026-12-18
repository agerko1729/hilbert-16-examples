import Quartic77.Flow.CCPolarInv
import Quartic77.Upper.Chord.BShapeEst

/-! # Extension of Flow.CCPolarInv down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
open Set Function Filter Real
open scoped Topology
set_option autoImplicit false

local notation "J" => Icc (1/10^4042:ℝ) 6
local notation "J'" => Ioo (1/10^4042:ℝ) 6
local notation "H" => Ioo (1/(2*10^4037):ℝ) 34

theorem polar_subset : Ioo (1/10^4037:ℝ) 33 ⊆ H := Ioo_subset_Ioo (by norm_num) (by norm_num)

namespace Shape.Est
variable (W : Shape.Est) {j b : Bool} {s h r : ℝ}
include W

omit W in
theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  A_smooth_of_tile (A_tile hr ha)

theorem distance {t : ℝ} (hr : r ∈ J) (ht : t ∈ J)
    (ha : A j b s r ∈ H) (hb : A j b s t ∈ H) :
    |r-t| ≤ 10^4040 * |A j b s r-A j b s t| := by
  wlog h : t ≤ r generalizing r t
  · rw [abs_sub_comm r, abs_sub_comm (A j b s r)]
    exact this ht hr hb ha (le_of_not_ge h)
  have K : Icc t r ⊆ J := Icc_subset_Icc ht.1 hr.2
  have hd : (1/10^4040)*(r-t) ≤ A j b s r - A j b s t :=
    Cap75.Upper.Polar.band_growth (Polar.radial_cont j b s) h hb ha (by norm_num)
      (fun _ hx hf => W.A_lower (K hx) (Ioo_subset_Icc_self hf))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hd,le_abs_self (A j b s r - A j b s t)]

theorem spec (hh : h ∈ H) : R j b s h ∈ J' ∧ A j b s (R j b s h) = h := by
  unfold R
  apply Classical.epsilon_spec (p := fun r => r ∈ J' ∧ A j b s r = h)
  have hc : ContinuousOn (A j b s) J := (Polar.radial_cont j b s).continuousOn
  have h₁ := (W.A_bottom j b s).trans hh.1
  have h₂ := hh.2.trans (W.A_top j b s)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1/10^4042:ℝ) ≤ 6) hc ⟨h₁.le,h₂.le⟩
  have hp : 1/10^4042 < x := lt_of_le_of_ne hx.1 (fun e => by rw [e,he] at h₁; exact lt_irrefl _ h₁)
  have hq : x < 6 := lt_of_le_of_ne hx.2 (fun e => by rw [← e,he] at h₂; exact lt_irrefl _ h₂)
  exact ⟨x,⟨hp,hq⟩,he⟩

theorem unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r := by
  obtain ⟨ha,hb⟩ := W.spec (j := j) (b := b) (s := s) hh
  have hd := W.distance (j := j) (b := b) (s := s) (Ioo_subset_Icc_self ha) hr
    (by rwa [hb]) (by rwa [he])
  rw [he,hb,sub_self,abs_zero,mul_zero] at hd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact A_smooth (Ioo_subset_Icc_self hr) (he.le.trans hh.2.le)

theorem R_lower (hh : h ∈ H) : 1/10^4040 ≤ d2 (A j b) s (R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact W.A_lower (Ioo_subset_Icc_self hr) (he.symm ▸ Ioo_subset_Icc_self hh)

theorem inv_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) := by
  let p := (s,h)
  let r := R j b s h
  let f := fun x : (ℝ × ℝ) × ℝ => A j b x.1.1 x.2 - x.1.2
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  have ha : ContDiffAt ℝ 1 (uncurry (A j b)) (s,r) :=
    (W.R_A_smooth hh).of_le (by norm_num)
  have hf : ContDiffAt ℝ 1 f (p,r) := by
    have hp : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) := by fun_prop
    exact (ha.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) hp).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p r)
    have hpos : 0 < d2 (A j b) s r :=
      lt_of_lt_of_le (by norm_num) (W.R_lower hh)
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
  change A j b x.1 (g x) - x.2 = A j b s (R j b s h) - h at ex
  rw [he,sub_self] at ex
  exact sub_eq_zero.mp ex

/-- Differentiate the inverse along a path that may vary both coordinates. -/
theorem deriv_path {x y : ℝ → ℝ} {t x' y' : ℝ} (hh : y t ∈ H)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun z => R j b (x z) (y z))
      ((y'-d1 (A j b) (x t) (R j b (x t) (y t))*x') / d2 (A j b) (x t) (R j b (x t) (y t))) t := by
  let u := fun z => R j b (x z) (y z)
  have hu : DifferentiableAt ℝ u t :=
    (along ((W.inv_smooth hh).differentiableAt (by norm_num)) hx hy).differentiableAt
  have he : (fun z => A j b (x z) (u z)) =ᶠ[𝓝 t] y :=
    (hy.continuousAt.eventually (isOpen_Ioo.mem_nhds hh)).mono (fun z hz => (W.spec hz).2)
  have hz := along ((W.R_A_smooth (j := j) (b := b) (s := x t) hh).differentiableAt (by norm_num)) hx hu.hasDerivAt
  have hval := hz.unique (hy.congr_of_eventuallyEq he)
  have hn : 0 < d2 (A j b) (x t) (u t) := lt_of_lt_of_le (by norm_num) (W.R_lower hh)
  have hdu : deriv u t = (y'-d1 (A j b) (x t) (u t)*x') / d2 (A j b) (x t) (u t) := by
    apply (eq_div_iff hn.ne').mpr
    linarith only [hval]
  exact hdu ▸ hu.hasDerivAt

end Shape.Est

end
end Center77.Wider
