import Quartic75.ChebFull
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Mixed return estimate on the uncut ovals

The analytic integral A(t, ζ) vanishes at t = 0. We use Schwarz's lemma
twice on the perturbation disk to bound A(t, ζ) / t − ∂ₜ A(0, ζ).
Cauchy's estimate on the offset disk then controls the derivative of
the error with respect to energy. Construction of A and identification
of its linear coefficient remain hypotheses.
-/

namespace Quartic75.Cheb

open Set Metric Filter
open scoped Topology

noncomputable section

/-- A bounded holomorphic function vanishing at zero has its divided
difference bounded by B/r. Subtracting the derivative at zero costs
a factor of two, and Schwarz's lemma gives the extra small factor. -/
theorem divided_bound {f : ℂ → ℂ} {r B : ℝ} {t : ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hb : ∀ w ∈ ball 0 r, ‖f w‖ ≤ B)
    (h₀ : f 0 = 0) (ht : ‖t‖ < r) (hne : t ≠ 0) :
    ‖f t / t - deriv f 0‖ ≤ 2 * B * ‖t‖ / r ^ 2 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt ht
  have hmap : MapsTo f (ball 0 r) (closedBall (f 0) B) := by
    intro w hw
    rw [h₀, mem_closedBall_zero_iff]
    exact hb w hw
  let g := dslope f 0
  have gb (w : ℂ) (hw : w ∈ ball 0 r) : ‖g w‖ ≤ B / r :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hd hmap hw
  have gd : DifferentiableOn ℂ g (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hd
  have gmap : MapsTo g (ball 0 r) (closedBall (g 0) (2 * (B / r))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    linarith only [norm_sub_le (g w) (g 0), gb w hw, gb 0 (mem_ball_self hr)]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball gd gmap (mem_ball_zero_iff.mpr ht)
  rw [dist_eq_norm, dist_zero_right] at h
  change ‖dslope f 0 t - dslope f 0 0‖ ≤ _ at h
  rw [dslope_of_ne _ hne, dslope_same, slope_def_field, h₀, sub_zero, sub_zero] at h
  convert h using 1
  ring

/-- The derivative in the perturbation variable is itself holomorphic
in the offset. The order of the product coordinates is (offset, step). -/
private theorem partial_diff {A : ℂ → ℂ → ℂ} {w : ℂ}
    (ha : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ A u.2 u.1) (w, 0)) :
    DifferentiableAt ℂ (fun z ↦ deriv (fun t ↦ A t z) 0) w := by
  have h : ContDiffAt ℂ (1 + 1) (Function.uncurry (fun z t ↦ A t z)) (w, 0) :=
    ha.contDiffAt
  have hd : ContDiffAt ℂ 1 (fun z ↦ fderiv ℂ (fun t ↦ A t z) 0) w :=
    ContDiffAt.fderiv_succ (g := fun _ ↦ 0) h contDiffAt_const
  exact (hd.clm_apply (g := fun _ ↦ 1) contDiffAt_const).differentiableAt (by simp)

private theorem tol_pos : 0 < tolerance := by
  have h : 0 < Data.tol := pow_pos (by norm_num) _
  unfold tolerance
  exact_mod_cast h

private theorem tol_le : tolerance ≤ 1 / 10^20 := by
  have h : Data.tol ≤ (1/10:ℚ)^20 :=
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)).le
  have hh : (Data.tol : ℝ) ≤ ((1/10:ℚ)^20 : ℚ) := Rat.cast_le.mpr h
  push_cast at hh
  rwa [one_div_pow] at hh

private theorem step_lt : step < tolerance^20 := by
  have h : (Data.eps : ℝ) < (Data.tol^20:ℚ) := Rat.cast_lt.mpr Data.eps_lt_tol_pow
  rwa [Rat.cast_pow] at h

private theorem step_mem : (step:ℂ) ∈ ball 0 (tolerance^6) := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos step_bounds.1]
  exact step_lt.trans (pow_lt_pow_right_of_lt_one₀ tol_pos (by linarith only [tol_le]) (by decide))

private theorem error_small :
    2 * 10^14 * step / (tolerance ^ 6) ^ 2 ≤ tolerance * (tolerance ^ 3 / 4) := by
  have ht := tol_pos
  have hfour : 8 * 10^14 * tolerance^4 ≤ 1 := by
    calc
      _ ≤ 8 * (10:ℝ)^14 * (1 / 10^20)^4 := by gcongr; exact tol_le
      _ ≤ _ := by norm_num
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * 10^14 * tolerance^20 := by gcongr; exact step_lt.le
    _ = (8 * 10^14 * tolerance^4) * (tolerance^16 / 4) := by ring
    _ ≤ 1 * (tolerance^16 / 4) := mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = _ := by ring

/-- The local chart at offset s. The two identities on the real axis are
needed only near zero. The arguments of A are perturbation t and offset ζ. -/
structure Mixed (c s : ℝ) (R M : ℝ → ℝ) (A : ℂ → ℂ → ℂ) : Prop where
  analytic : ∀ t ∈ ball 0 (tolerance^6), ∀ ζ ∈ closedBall 0 (tolerance^3 / 4),
    AnalyticAt ℂ (fun u : ℂ × ℂ ↦ A u.2 u.1) (ζ, t)
  bound : ∀ t ∈ ball 0 (tolerance^6), ∀ ζ ∈ closedBall 0 (tolerance^3 / 4),
    ‖A t ζ‖ ≤ 10^14
  zero : ∀ ζ ∈ closedBall 0 (tolerance^3 / 4), A 0 ζ = 0
  linear : ∀ᶠ ζ : ℝ in 𝓝 0, (deriv (fun t ↦ A t ζ) 0).re = M (s + ζ)
  displacement : ∀ᶠ ζ : ℝ in 𝓝 0,
    (A step ζ).re = (R (c + (s + ζ)) - (c + (s + ζ))) / sigma

/-- Holomorphic error in the offset variable. -/
def errorIntegral (A : ℂ → ℂ → ℂ) (ζ : ℂ) : ℂ :=
  A step ζ / step - deriv (fun t ↦ A t ζ) 0

variable {c s : ℝ} {R M : ℝ → ℝ} {A : ℂ → ℂ → ℂ}

private theorem Mixed.slice (h : Mixed c s R M A)
    {w : ℂ} (hw : w ∈ closedBall 0 (tolerance^3 / 4)) :
    AnalyticAt ℂ (A step) w := by
  exact (h.analytic _ step_mem _ hw).comp (f := fun z : ℂ ↦ (z, (step:ℂ)))
    (analyticAt_id.prod analyticAt_const)

theorem Mixed.error_diff (h : Mixed c s R M A)
    {w : ℂ} (hw : w ∈ closedBall 0 (tolerance^3 / 4)) :
    DifferentiableAt ℂ (errorIntegral A) w := by
  have hz : (0:ℂ) ∈ ball 0 (tolerance^6) := mem_ball_self (pow_pos tol_pos 6)
  exact ((h.slice hw).differentiableAt.div_const _).sub (partial_diff (h.analytic 0 hz w hw))

theorem Mixed.error_bound (h : Mixed c s R M A)
    {w : ℂ} (hw : w ∈ closedBall 0 (tolerance^3 / 4)) :
    ‖errorIntegral A w‖ ≤ tolerance * (tolerance^3 / 4) := by
  have hd : DifferentiableOn ℂ (fun t ↦ A t w) (ball 0 (tolerance^6)) := by
    intro t ht
    exact ((h.analytic t ht w hw).comp (analyticAt_const.prod analyticAt_id))
      |>.differentiableAt.differentiableWithinAt
  have hn : (step:ℂ) ≠ 0 := by exact_mod_cast step_bounds.1.ne'
  have hbound := divided_bound hd (fun t ht ↦ h.bound t ht w hw)
    (h.zero w hw) (mem_ball_zero_iff.mp step_mem) hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos step_bounds.1] at hbound
  exact hbound.trans error_small

theorem Mixed.cauchy (h : Mixed c s R M A) :
    ‖errorIntegral A 0‖ ≤ tolerance ∧ ‖deriv (errorIntegral A) 0‖ ≤ tolerance := by
  have hr : 0 < tolerance^3 / 4 := div_pos (pow_pos tol_pos 3) (by norm_num)
  have hr' : tolerance^3 / 4 ≤ 1 := by
    have ht : tolerance ≤ 1 := by linarith only [tol_le]
    linarith only [pow_le_one₀ (n := 3) tol_pos.le ht]
  have hd : DifferentiableOn ℂ (errorIntegral A) (closedBall 0 (tolerance^3 / 4)) :=
    fun _ hw ↦ (h.error_diff hw).differentiableWithinAt
  refine ⟨(h.error_bound (mem_closedBall_self hr.le)).trans
    (mul_le_of_le_one_right tol_pos.le hr'), ?_⟩
  have hd' := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball subset_rfl) (fun _ hw ↦ h.error_bound (sphere_subset_closedBall hw))
  rwa [mul_div_cancel_right₀ _ hr.ne'] at hd'

private theorem shift (x : ℝ) : Tendsto (fun y : ℝ ↦ y - x) (𝓝 x) (𝓝 0) := by
  simpa only [sub_self] using (show Continuous (fun y : ℝ ↦ y - x) by fun_prop).tendsto x

theorem Mixed.real_error (h : Mixed c s R M A) :
    finiteError c R M =ᶠ[𝓝 s] fun x ↦ (errorIntegral A (↑(x - s) : ℂ)).re := by
  filter_upwards [(shift s).eventually h.linear, (shift s).eventually h.displacement]
    with x hl hd
  rw [show s + (x - s) = x by ring] at hl hd
  rw [errorIntegral, Complex.sub_re, Complex.div_ofReal_re, hl, hd, div_div]
  rfl

theorem Mixed.estimate (h : Mixed c s R M A) :
    DifferentiableAt ℝ (finiteError c R M) s ∧
    |finiteError c R M s| ≤ tolerance ∧ |deriv (finiteError c R M) s| ≤ tolerance := by
  have hw : (0:ℂ) ∈ closedBall 0 (tolerance^3 / 4) := by
    apply mem_closedBall_self
    exact (div_pos (pow_pos tol_pos 3) (by norm_num)).le
  have hd₀ : HasDerivAt (fun x : ℝ ↦ (errorIntegral A x).re)
      (deriv (errorIntegral A) 0).re 0 := (h.error_diff hw).hasDerivAt.real_of_complex
  have hs := (hasDerivAt_id s).sub_const s
  have hd := (hd₀.comp_of_eq s hs (sub_self s).symm).congr_of_eventuallyEq h.real_error
  rw [mul_one] at hd
  have hv := h.real_error.self_of_nhds
  simp only [sub_self, Complex.ofReal_zero] at hv
  have hb := h.cauchy
  rw [hv, hd.deriv]
  exact ⟨hd.differentiableAt, (Complex.abs_re_le_norm _).trans hb.1,
    (Complex.abs_re_le_norm _).trans hb.2⟩

/-- The chart identity also gives regularity of the section map. -/
theorem Mixed.regular (h : Mixed c s R M A) : ContDiffAt ℝ 1 R (c+s) := by
  have hw : (0:ℂ) ∈ closedBall 0 (tolerance^3 / 4) := by
    apply mem_closedBall_self
    exact (div_pos (pow_pos tol_pos 3) (by norm_num)).le
  have hd : ContDiffAt ℝ 1 (fun x : ℝ ↦ (A step x).re) 0 :=
    (h.slice hw).contDiffAt.real_of_complex
  have hshift : ContDiffAt ℝ 1 (fun x ↦ x - (c+s)) (c+s) := by fun_prop
  rw [← sub_self (c+s)] at hd
  have hreg : ContDiffAt ℝ 1 (fun x ↦ x + sigma * (A step (↑(x-(c+s)):ℂ)).re) (c+s) :=
    contDiffAt_id.add (contDiffAt_const.mul
      (hd.comp (c+s) (f := fun x ↦ x - (c+s)) hshift))
  apply hreg.congr_of_eventuallyEq
  filter_upwards [(shift (c+s)).eventually h.displacement] with x hx
  rw [show c + (s + (x - (c+s))) = x by ring] at hx
  rw [eq_div_iff sigma_bounds.1.ne'] at hx
  linarith only [hx]

/-- One chart, possibly different at each offset, suffices. -/
theorem perturbation_of_mixed
    (h : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10), ∃ A, Mixed c s R M A) :
    Perturbation c R M := by
  have hb := fun s hs ↦ (h s hs).choose_spec.estimate
  exact ⟨fun s hs ↦ (hb s hs).1, fun s hs ↦ (hb s hs).2.1, fun s hs ↦ (hb s hs).2.2⟩

/-- Reduction of the sixteen energy brackets to the local analytic
return charts, the series remainder, and the coefficient enclosures. -/
theorem fixed_brackets_of_mixed {p : Fin 24 → ℝ} {E : ℂ → ℂ}
    (hp : ∀ j, |p j - coeff j| ≤ 1 / 10 ^ 9)
    (hm : Tail ordinary M p E)
    (h : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10), ∃ A, Mixed c s R M A) :
    Brackets c ordinary R := by
  refine fixed_brackets ?_ hp hm (perturbation_of_mixed h)
  intro z hz
  have he := energy_offset (c := c) ordinary_bounds.1 ordinary_bounds.2 hz
  obtain ⟨_, ha⟩ := h (energy c ordinary z - c) he
  have hd := ha.regular.differentiableAt (by simp)
  rwa [show c + (energy c ordinary z - c) = energy c ordinary z by ring] at hd

end
end Quartic75.Cheb
