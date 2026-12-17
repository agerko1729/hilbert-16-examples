import Quartic75.Exterior.EAPolarBase
import Quartic75.Flow.UMPolarBand
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Regular inverse of the annular energy

Only upward crossings are possible in the admissible band. At its
upper edge, comparison of the two charts uses the smaller radius.
-/
namespace Annular75
noncomputable section
open Set Function Filter Real
open scoped Topology
set_option autoImplicit false

local notation "J" => Icc (1/10^6:ℝ) 6
local notation "J'" => Ioo (1/10^6:ℝ) 6

theorem polar_subset {j : Bool} :
    Ioo (57/10:ℝ) (hi j) ⊆ Ioo (565/100:ℝ) (hi j) :=
  Ioo_subset_Ioo (by norm_num) le_rfl

namespace Shape.Est
variable (W : Shape.Est) {j b : Bool} {s h r : ℝ}
local notation "H" => Ioo (565/100:ℝ) (hi j)
local notation "H'" => Ioo (57/10:ℝ) (hi j)
include W

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  W.smooth (W.A_tile hr ha)

theorem radial_cont (j b : Bool) (s : ℝ) : Continuous (A j b s) := by
  have hh : Continuous (fun t : ℝ => (s,t)) := continuous_const.prodMk continuous_id
  have hk := (W.continuous j b).comp hh
  exact hk

theorem distance {t : ℝ} (hr : r ∈ J) (ht : t ∈ J)
    (ha : A j b s r ∈ H) (hb : A j b s t ∈ H) :
    |r-t| ≤ 10^7 * |A j b s r-A j b s t| := by
  wlog h : t ≤ r generalizing r t
  · rw [abs_sub_comm r, abs_sub_comm (A j b s r)]
    exact this ht hr hb ha (le_of_not_ge h)
  have K : Icc t r ⊆ J := Icc_subset_Icc ht.1 hr.2
  have hd : (1/10^7)*(r-t) ≤ A j b s r - A j b s t :=
    Cap75.Upper.Polar.band_growth (W.radial_cont j b s) h hb ha (by norm_num)
      (fun _ hx hf => W.A_lower (K hx) (Ioo_subset_Icc_self hf))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hd,le_abs_self (A j b s r - A j b s t)]

theorem spec (hh : h ∈ H) : R j b s h ∈ J' ∧ A j b s (R j b s h) = h := by
  unfold R
  apply Classical.epsilon_spec (p := fun r => r ∈ J' ∧ A j b s r = h)
  have hc : ContinuousOn (A j b s) J := (W.radial_cont j b s).continuousOn
  have h₁ := (W.A_bottom j b s).trans hh.1
  have h₂ := hh.2.trans (W.A_top j b s)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1/10^6:ℝ) ≤ 6) hc ⟨h₁.le,h₂.le⟩
  have hp : 1/10^6 < x := lt_of_le_of_ne hx.1 (fun e => by rw [e,he] at h₁; exact lt_irrefl _ h₁)
  have hq : x < 6 := lt_of_le_of_ne hx.2 (fun e => by rw [← e,he] at h₂; exact lt_irrefl _ h₂)
  exact ⟨x,⟨hp,hq⟩,he⟩

theorem unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r := by
  obtain ⟨ha,hb⟩ := W.spec (j := j) (b := b) (s := s) hh
  have hd := W.distance (j := j) (b := b) (s := s) (Ioo_subset_Icc_self ha) hr
    (by rwa [hb]) (by rwa [he])
  rw [he,hb,sub_self,abs_zero,mul_zero] at hd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))

theorem joint (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact W.A_smooth (Ioo_subset_Icc_self hr) (he.le.trans hh.2.le)

theorem lower (hh : h ∈ H) : 1/10^7 ≤ d2 (A j b) s (R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact W.A_lower (Ioo_subset_Icc_self hr) (he.symm ▸ Ioo_subset_Icc_self hh)

theorem inv_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) := by
  let p := (s,h)
  let r := R j b s h
  let f := fun x : (ℝ × ℝ) × ℝ => A j b x.1.1 x.2 - x.1.2
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  have ha : ContDiffAt ℝ 1 (uncurry (A j b)) (s,r) :=
    (W.joint hh).of_le (by norm_num)
  have hf : ContDiffAt ℝ 1 f (p,r) := by
    have hp : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) := by fun_prop
    exact (ha.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) hp).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p r)
    have hpos : 0 < d2 (A j b) s r :=
      lt_of_lt_of_le (by norm_num) (W.lower hh)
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
  have hz := along ((W.joint (j := j) (b := b) (s := x t) hh).differentiableAt (by norm_num)) hx hu.hasDerivAt
  have hval := hz.unique (hy.congr_of_eventuallyEq he)
  have hn : 0 < d2 (A j b) (x t) (u t) := lt_of_lt_of_le (by norm_num) (W.lower hh)
  have hdu : deriv u t = (y'-d1 (A j b) (x t) (u t)*x') / d2 (A j b) (x t) (u t) := by
    apply (eq_div_iff hn.ne').mpr
    linarith only [hval]
  exact hdu ▸ hu.hasDerivAt

/-- Every radius no larger than the selected one has height at most the
selected level, even if its height is outside the admissible band. -/
theorem below (hh : h ∈ H) (hr : r ∈ J) (hle : r ≤ R j b s h) :
    A j b s r ≤ h := by
  by_contra! hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr.1 (W.radial_cont j b s).continuousOn
    ⟨((W.A_bottom j b s).trans hh.1).le,hn.le⟩
  have eq := W.unique hh ⟨ht.1,ht.2.trans hr.2⟩ he
  have htr : t < r := lt_of_le_of_ne ht.2 (fun e => by rw [e] at he; exact hn.ne' he)
  exact (not_lt_of_ge hle) (eq.symm ▸ htr)

private theorem compare {h' : ℝ} (hh : h ∈ H') (hh' : h' ∈ H') (hd : |h-h'| ≤ tiny)
    (hr : r ∈ J) (hle : r ≤ R j b s h') (hc : |A j b s r-h| ≤ G^25*tiny) :
    |r-R j b s h'| ≤ G^26*tiny := by
  have he : G^25*tiny ≤ 1/10^6 := by
    have ht := suppressed (m:=25) (n:=1) (by decide)
    rw [pow_one] at ht
    exact ht.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 6 (by decide)))
  have hv : A j b s r ∈ H :=
    ⟨by linarith only [(abs_le.mp hc).1,hh.1,he],(W.below (polar_subset hh') hr hle).trans_lt hh'.2⟩
  obtain ⟨hr',hhx⟩ := W.spec (b:=b) (s:=s) (polar_subset hh')
  have hdiff := W.distance hr (Ioo_subset_Icc_self hr') hv (hhx.symm ▸ polar_subset hh')
  rw [hhx] at hdiff
  have ha := abs_sub_le (A j b s r) h h'
  have h₁ := G_step (G_ge 8 (by decide)) 25
  rw [show 25+1=26 by rfl] at h₁
  have h₂ := G_mono (m:=0) (n:=25) (by decide)
  rw [pow_zero] at h₂
  have hg : 10^7*(G^25+1) ≤ G^26 := by linarith only [h₁,h₂]
  linarith only [ha,hdiff,hc,hd,mul_le_mul_of_nonneg_right hg tiny_pos.le]

theorem R_close {h' : ℝ} (hh : h ∈ H') (hh' : h' ∈ H') (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^26*tiny := by
  rcases le_total (R j true s h) (R j false s h') with ht | ht
  · obtain ⟨hr,he⟩ := W.spec (s:=s) (b:=true) (polar_subset hh)
    have hc := W.A_close (Ioo_subset_Icc_self hr) (he.le.trans hh.2.le)
    rw [he,abs_sub_comm] at hc
    exact W.compare hh hh' hd (Ioo_subset_Icc_self hr) ht hc
  · obtain ⟨hr,he⟩ := W.spec (s:=s) (b:=false) (polar_subset hh')
    have hc := W.A_close (Ioo_subset_Icc_self hr) (he.le.trans hh'.2.le)
    rw [he] at hc
    rw [abs_sub_comm] at hd ⊢
    exact W.compare hh' hh hd (Ioo_subset_Icc_self hr) ht hc

variable {h' : ℝ}

theorem R_mem (hh : h ∈ H') : R j b s h ∈ Ioo (1/10^6:ℝ) 6 :=
  (W.spec (polar_subset hh)).1

theorem A_R (hh : h ∈ H') : A j b s (R j b s h) = h :=
  (W.spec (polar_subset hh)).2

theorem R_unique (hh : h ∈ H') (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  W.unique (polar_subset hh) hr he

theorem R_smooth (hh : h ∈ H') : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  W.inv_smooth (polar_subset hh)

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H') (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s := by
  simpa only [id_eq, mul_one] using
    W.deriv_path (j := j) (b := b) (polar_subset hh) (hasDerivAt_id s) hd

theorem R_s (hh : h ∈ H') :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s := by
  simpa only [zero_sub] using W.R_along (j := j) (b := b) (h := fun _ => h) hh (hasDerivAt_const s h)

theorem R_h (hh : h ∈ H') : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h := by
  simpa only [id_eq, mul_zero, sub_zero, one_div] using
    W.deriv_path (j := j) (b := b) (y := id) (polar_subset hh) (hasDerivAt_const h s) (hasDerivAt_id h)

theorem R_tile' (hh : h ∈ H') (b' : Bool) : tile j (V s (R j b s h)) (X j b' s (R j b s h)) :=
  W.A_tile' (Ioo_subset_Icc_self (W.R_mem hh)) ((W.A_R hh).le.trans hh.2.le) b'

theorem R_tile (hh : h ∈ H') : tile j (V s (R j b s h)) (X j b s (R j b s h)) := W.R_tile' hh b

theorem R_lower (hh : h ∈ H') : 1/10^7 ≤ d2 (A j b) s (R j b s h) :=
  W.lower (polar_subset hh)

theorem R_A_smooth (hh : h ∈ H') : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) :=
  W.joint (polar_subset hh)

theorem R_lip (hh : h ∈ H') (hh' : h' ∈ H') :
    |R j b s h - R j b s h'| ≤ 10^7 * |h-h'| := by
  have hd := W.distance (j := j) (b := b) (s := s)
    (Ioo_subset_Icc_self (W.R_mem (j := j) (b := b) (s := s) hh))
    (Ioo_subset_Icc_self (W.R_mem (j := j) (b := b) (s := s) hh'))
    (by rw [W.A_R hh]; exact polar_subset hh) (by rw [W.A_R hh']; exact polar_subset hh')
  rwa [W.A_R hh,W.A_R hh'] at hd

end Shape.Est
end
end Annular75
