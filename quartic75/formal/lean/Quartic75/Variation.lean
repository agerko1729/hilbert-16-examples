import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A scalar variational equation for planar returns

Sections carrying the energy label must use the same differential
`B = dE − σ Θ` as the trajectory. In the plane its value on a
transverse variation satisfies a scalar linear equation independent
of the tangential part of that variation.
-/

noncomputable section
namespace Quartic75.Variation

open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology Interval

abbrev Plane := ℝ × ℝ
abbrev Covector := Plane →L[ℝ] ℝ
abbrev Form := Plane → Covector

def D (β : Form) (x u v : Plane) : ℝ :=
  fderiv ℝ β x u v - fderiv ℝ β x v u

def horizontal : Plane := (1, 0)
def vertical : Plane := (0, 1)

def pull (B : Form) (z : Plane → Plane) (h : Plane) (p : Plane) : ℝ :=
  B (z p) (fderiv ℝ z p h)

lemma plane_expand (u : Plane) : u = u.1 • horizontal + u.2 • vertical := by
  ext <;> simp [horizontal, vertical]

lemma eval_coord (α : Covector) (v : Plane) :
    α v = v.1 * α horizontal + v.2 * α vertical := by
  conv_lhs => rw [plane_expand v, map_add, map_smul, map_smul]
  rfl

/-- The exterior derivative of a one-form in the plane has one scalar coefficient. -/
lemma D_coord (B : Form) (p u v : Plane) :
    D B p u v = (u.1*v.2-u.2*v.1) * D B p horizontal vertical := by
  unfold D
  conv_lhs =>
    rw [plane_expand u, plane_expand v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

lemma D_dual (B : Form) (α : Covector) (p N T U : Plane)
    (hN : α N = 1) (hT : α T = 0) :
    D B p U T = α U * D B p N T := by
  have e : α N * D B p U T = α U * D B p N T - α T * D B p N U := by
    rw [eval_coord α N, eval_coord α U, eval_coord α T,
      D_coord B p U T, D_coord B p N T, D_coord B p N U]
    ring
  simpa only [hN, hT, one_mul, zero_mul, sub_zero] using e

def eqForm (E : Plane → ℝ) (Θ : Form) (σ : ℝ) : Form :=
  fun x => fderiv ℝ E x - σ • Θ x

lemma d_eqForm {E : Plane → ℝ} {Θ : Form} {σ : ℝ} {p : Plane}
    (he : ContDiffAt ℝ 2 E p) (ht : DifferentiableAt ℝ Θ p)
    (u v : Plane) :
    D (eqForm E Θ σ) p u v = -σ * D Θ p u v := by
  have hd := (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := he.isSymmSndFDerivAt (by simp)
  have hq := (hd.hasFDerivAt.sub (ht.hasFDerivAt.const_smul σ)).fderiv
  change fderiv ℝ (eqForm E Θ σ) p = _ at hq
  simp only [D, hq, sub_apply, smul_apply, smul_eq_mul]
  rw [hs.eq u v]
  ring

/-- Differentiate the pulled-back one-form in a fixed direction. -/
lemma pull_hasFDerivAt {B : Form} {z : Plane → Plane} {p : Plane}
    (hz : ContDiffAt ℝ 2 z p) (hb : DifferentiableAt ℝ B (z p)) (u : Plane) :
    HasFDerivAt (pull B z u)
      ((B (z p)).comp ((fderiv ℝ (fderiv ℝ z) p).flip u) +
        ((fderiv ℝ B (z p)).comp (fderiv ℝ z p)).flip (fderiv ℝ z p u)) p := by
  have hd := (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht := hb.hasFDerivAt.comp p (hz.differentiableAt (by norm_num)).hasFDerivAt
  have hu := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u p)
  simpa [pull, Function.comp_def] using ht.clm_apply hu

lemma pull_comm {B : Form} {z : Plane → Plane} {p : Plane}
    (hz : ContDiffAt ℝ 2 z p) (hb : DifferentiableAt ℝ B (z p)) (u v : Plane) :
    fderiv ℝ (pull B z v) p u - fderiv ℝ (pull B z u) p v =
      D B (z p) (fderiv ℝ z p u) (fderiv ℝ z p v) := by
  have hs := hz.isSymmSndFDerivAt (by simp)
  rw [(pull_hasFDerivAt hz hb v).fderiv, (pull_hasFDerivAt hz hb u).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, D]
  rw [hs.eq u v]
  ring

private lemma horizontal_deriv (t F : ℝ) : HasDerivAt (fun v => (v,F)) horizontal t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t F)

private lemma vertical_deriv (t F : ℝ) : HasDerivAt (fun x => (t,x)) vertical F :=
  (hasDerivAt_const F t).prodMk (hasDerivAt_id' F)

lemma D_swap (B : Form) (p u v : Plane) : D B p u v = -D B p v u := by
  unfold D
  ring

/-- The normal can be chosen independently on each arc of the trajectory. -/
theorem D_normal_independent (B : Form) (α : Covector) (p N M T : Plane)
    (hN : α N = 1) (hM : α M = 1) (hT : α T = 0) :
    D B p M T = D B p N T := by
  rw [D_dual B α p N T M hN hT, hM, one_mul]

def rate (Θ : Form) (z : Plane → Plane) (N : ℝ → Plane) (F t : ℝ) : ℝ :=
  D Θ (z (t,F)) (N t) (fderiv ℝ z (t,F) horizontal)

/-- The trajectories near the given energy label annihilate the one-form
`dE − σ Θ`. Evaluating it on the transverse variation gives a scalar ODE. -/
theorem scalar_equation {E : Plane → ℝ} {Θ : Form} {σ t F : ℝ}
    {z : Plane → Plane} {N : ℝ → Plane}
    (hz : ContDiffAt ℝ 2 z (t,F)) (he : ContDiffAt ℝ 2 E (z (t,F)))
    (ht : DifferentiableAt ℝ Θ (z (t,F)))
    (hm : ∀ᶠ x in 𝓝 F, pull (eqForm E Θ σ) z horizontal (t,x) = 0)
    (hn : eqForm E Θ σ (z (t,F)) (N t) = 1) :
    HasDerivAt (fun v => pull (eqForm E Θ σ) z vertical (v,F))
      (σ * pull (eqForm E Θ σ) z vertical (t,F) * rate Θ z N F t) t := by
  let B := eqForm E Θ σ
  have hb : DifferentiableAt ℝ B (z (t,F)) :=
    ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).sub
      (ht.const_smul σ)
  have hd (u : Plane) := (pull_hasFDerivAt hz hb u).differentiableAt.hasFDerivAt
  have hv := (hd horizontal).comp_hasDerivAt F (vertical_deriv t F)
  have hv0 : fderiv ℝ (pull B z horizontal) (t,F) vertical = 0 :=
    hv.unique ((hasDerivAt_const F (0 : ℝ)).congr_of_eventuallyEq hm)
  have h := pull_comm hz hb horizontal vertical
  rw [hv0, sub_zero] at h
  have hv' := (hd vertical).comp_hasDerivAt t (horizontal_deriv t F)
  rw [h, show B = eqForm E Θ σ from rfl, d_eqForm he ht, D_swap Θ,
    D_dual Θ _ _ (N t) _ _ hn hm.self_of_nhds, neg_mul_neg, ← mul_assoc] at hv'
  exact hv'

/-- Integrate a scalar equation using an integrating factor. Only continuity
on the closed time interval is needed for the rate. -/
theorem scalar_endpoint {w r : ℝ → ℝ} {σ : ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    (hode : ∀ t ∈ Ioo 0 1, HasDerivAt w (σ * w t * r t) t) :
    w 1 = w 0 * Real.exp (σ * ∫ t in (0 : ℝ)..1, r t) := by
  let A : ℝ → ℝ := fun v => ∫ t in (0 : ℝ)..v, r t
  have ha : ContinuousOn A (Icc 0 1) := by
    have h : IntegrableOn r (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hr.integrableOn_Icc
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval h
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt A (r t) t := by
    intro t ht
    have ho := hr.mono Ioo_subset_Icc_self
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (ho.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (ho.continuousAt (isOpen_Ioo.mem_nhds ht))
    exact (hr.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  let V := fun t => w t * Real.exp (-(σ * A t))
  have hc : ContinuousOn V (Icc 0 1) :=
    hw.mul ((continuousOn_const.mul ha).neg.rexp)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt V 0 t := by
    intro t ht
    have h := (hode t ht).mul (((hderiv t ht).const_mul σ).neg.exp)
    convert h using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) zero_le_one hc hd intervalIntegrable_const
  have eq : V 1 = V 0 := sub_eq_zero.mp (by simpa using h.symm)
  simp only [V, A, intervalIntegral.integral_same, mul_zero, Real.exp_zero,
    div_one, Real.exp_neg, ← div_eq_mul_inv] at eq
  exact (div_eq_iff (Real.exp_ne_zero _)).mp eq

/-- Energy derivative on a transverse slice of the family. -/
lemma slice_deriv {E : Plane → ℝ} {z : Plane → Plane} {t F : ℝ}
    (hz : DifferentiableAt ℝ z (t,F)) (he : DifferentiableAt ℝ E (z (t,F))) :
    HasDerivAt (fun x => E (z (t,x))) (pull (fderiv ℝ E) z vertical (t,F)) F :=
  he.hasFDerivAt.comp_hasDerivAt F
    (hz.hasFDerivAt.comp_hasDerivAt F (vertical_deriv t F))

/-- Restrict two covectors to a common tangent line with direction `L`.
The second is a scalar multiple of the first if the first is nonzero there. -/
lemma section_ratio (dE Θ : Covector) (L U : Plane)
    (he : dE L ≠ 0) (hu : ∃ a : ℝ, U = a • L) :
    Θ U = (Θ L / dE L) * dE U := by
  rcases hu with ⟨a, rfl⟩
  simp only [map_smul, smul_eq_mul]
  field_simp

lemma pull_endpoint {E : Plane → ℝ} {Θ : Form} {σ b : ℝ}
    {z : Plane → Plane} {p : Plane}
    (hb : pull Θ z vertical p = b * pull (fderiv ℝ E) z vertical p) :
    pull (eqForm E Θ σ) z vertical p = (1 - σ*b) * pull (fderiv ℝ E) z vertical p := by
  simp only [pull] at hb
  simp only [pull, eqForm, sub_apply, smul_apply, smul_eq_mul, hb]
  ring

def multiplier (σ J b₀ b₁ : ℝ) :=
  Real.exp (σ * J) * (1 - σ*b₀) / (1 - σ*b₁)

/-- Derivative of an energy-labeled passage map. The endpoint restrictions
`hb₀` and `hb₁` hold by `section_ratio` at transverse sections. The path can be
parametrized in either time direction. -/
theorem passage_deriv {E : Plane → ℝ} {Θ : Form} {σ F b₀ b₁ : ℝ}
    {z : Plane → Plane} {N : ℝ → Plane} {P : ℝ → ℝ}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F))
    (he : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 E (z (t,F)))
    (ht : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ Θ (z (t,F)))
    (hm : ∀ t ∈ Icc 0 1, ∀ᶠ x in 𝓝 F, pull (eqForm E Θ σ) z horizontal (t,x) = 0)
    (hn : ∀ t ∈ Icc 0 1, eqForm E Θ σ (z (t,F)) (N t) = 1)
    (hr : ContinuousOn (rate Θ z N F) (Icc 0 1))
    (hi : ∀ᶠ x in 𝓝 F, E (z (0,x)) = x)
    (hf : ∀ᶠ x in 𝓝 F, P x = E (z (1,x)))
    (hb₀ : pull Θ z vertical (0,F) = b₀ * pull (fderiv ℝ E) z vertical (0,F))
    (hb₁ : pull Θ z vertical (1,F) = b₁ * pull (fderiv ℝ E) z vertical (1,F))
    (hb : 1 - σ*b₁ ≠ 0) :
    HasDerivAt P (multiplier σ (∫ t in (0 : ℝ)..1, rate Θ z N F t) b₀ b₁) F := by
  have ode (t : ℝ) (h : t ∈ Icc 0 1) :=
    scalar_equation (hz t h) (he t h) (ht t h) (hm t h) (hn t h)
  have h := scalar_endpoint (fun t ht => (ode t ht).continuousAt.continuousWithinAt)
    hr (fun t ht => ode t (Ioo_subset_Icc_self ht))
  have ds (t : ℝ) (h : t ∈ Icc 0 1) :=
    slice_deriv ((hz t h).differentiableAt (by norm_num))
      ((he t h).differentiableAt (by norm_num))
  have h₀ := (ds 0 ⟨le_rfl, zero_le_one⟩).unique
    ((hasDerivAt_id' F).congr_of_eventuallyEq hi)
  have h₁ := (ds 1 ⟨zero_le_one, le_rfl⟩).congr_of_eventuallyEq hf
  rw [pull_endpoint hb₀, pull_endpoint hb₁, h₀, mul_one] at h
  have e : pull (fderiv ℝ E) z vertical (1,F) =
      multiplier σ (∫ t in (0 : ℝ)..1, rate Θ z N F t) b₀ b₁ := by
    apply (eq_div_iff hb).mpr
    simpa only [mul_comm] using h
  rwa [e] at h₁

/-- At a fixed point on the same section the endpoint correction disappears. -/
lemma multiplier_same (σ J b : ℝ) (h : 1 - σ*b ≠ 0) :
    multiplier σ J b b = Real.exp (σ*J) := by
  exact mul_div_cancel_right₀ _ h

end Quartic75.Variation
