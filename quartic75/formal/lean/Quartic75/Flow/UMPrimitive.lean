import Quartic75.Flow.LMNominalPath

/-!
# A primitive on the central levels

For either rotated coordinate, eliminating the other one gives
`C*Q - K = C-1 + D*x²`. With `t = log Q` and fixed height `f`,
the left side is `C*exp t - exp (m*(f-t))`. This increasing
bijection of the line gives continuous positive representatives
of `Q` and `K` for every real `x`, including zero.

The conic identities and the equation of the tangent determine
`dQ` in terms of `dx`. We integrate the two coordinate terms of
the reduced differential separately. No inverse angular speed
or choice of quadrant enters the primitive.
-/

namespace Cap75.Nominal
open Quartic75 Dyadic Dyadic.ChordForm Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false
noncomputable section

namespace Oval

private def balance (f C t : ℝ) := C * Real.exp t - Real.exp (Chart.m * (f-t))

private lemma increasing (f : ℝ) {C : ℝ} (hC : 0 < C) : StrictMono (balance f C) := by
  intro x y h
  unfold balance
  exact sub_lt_sub (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hC)
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left h f) Chart.m_pos))

private lemma surjective (f : ℝ) {C : ℝ} (hC : 0 < C) : Function.Surjective (balance f C) := by
  intro x
  let u := min 0 (f-(C-x)/Chart.m)
  let v := max f ((x+1)/C)
  have hl : balance f C u ≤ x := by
    have h₁ : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
    have h₂ : (C-x)/Chart.m ≤ f-u := by
      have h : u ≤ f-(C-x)/Chart.m := min_le_right _ _
      linarith only [h]
    unfold balance
    linarith only [mul_le_mul_of_nonneg_left h₁ hC.le,
      (div_le_iff₀ Chart.m_pos).mp h₂,Real.add_one_le_exp (Chart.m*(f-u))]
  have hr : x ≤ balance f C v := by
    have h₁ : Real.exp (Chart.m*(f-v)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le (sub_nonpos.mpr (le_max_left _ _)))
    have h₂ : (x+1)/C ≤ v := le_max_right _ _
    unfold balance
    linarith only [hC,h₁,(div_le_iff₀ hC).mp h₂,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) hC.le]
  have hc : Continuous (balance f C) := by unfold balance; fun_prop
  exact intermediate_value_univ u v hc ⟨hl,hr⟩

private def iso (f : ℝ) {C : ℝ} (hC : 0 < C) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (increasing f hC) (surjective f hC)

private def logQ (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  (iso f hC).symm (C-1+D*x^2)

private lemma logQ_cont (f D : ℝ) {C : ℝ} (hC : 0 < C) : Continuous (logQ f D hC) :=
  (iso f hC).symm.continuous.comp (by fun_prop)

private def Z (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) := Real.exp (logQ f D hC x)
private def K (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) := Real.exp (Chart.m * (f-logQ f D hC x))

private lemma recover {f D C x z k : ℝ} (hC : 0 < C) (hz : 0 < z) (hk : 0 < k)
    (he : Real.log z + Real.log k / Chart.m = f) (hc : C*z-k = C-1+D*x^2) :
    Z f D hC x = z ∧ K f D hC x = k := by
  have hm := Chart.m_pos.ne'
  have h : Real.exp (Chart.m * (f - Real.log z)) = k := by
    rw [← he,add_sub_cancel_left,mul_div_cancel₀ _ hm,Real.exp_log hk]
  have hd : iso f hC (Real.log z) = C-1+D*x^2 := by
    change balance f C (Real.log z) = _
    rw [balance,Real.exp_log hz,h,hc]
  have hl : logQ f D hC x = Real.log z := by
    rw [logQ,← hd,OrderIso.symm_apply_apply]
  rw [Z,K,hl,Real.exp_log hz,h]
  exact ⟨rfl,rfl⟩

private def density (A : ℝ → ℝ) (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  let z := Z f D hC x
  let k := K f D hC x
  A z * (2*D*x^2) / (z*k*(C*z+Chart.m*k))

private lemma density_cont {A : ℝ → ℝ} (hA : Continuous A) (f D : ℝ) {C : ℝ} (hC : 0 < C) :
    Continuous (density A f D hC) := by
  have hl := logQ_cont f D hC
  have hz : Continuous (Z f D hC) := hl.rexp
  have hk : Continuous (K f D hC) := (continuous_const.mul (continuous_const.sub hl)).rexp
  have hn (x : ℝ) : Z f D hC x * K f D hC x * (C*Z f D hC x + Chart.m*K f D hC x) ≠ 0 := by
    have h₁ : 0 < Z f D hC x := Real.exp_pos _
    have h₂ : 0 < K f D hC x := Real.exp_pos _
    have hm := Chart.m_pos
    positivity
  unfold density
  exact ((hA.comp hz).mul (continuous_const.mul (continuous_id.pow 2))).div
    ((hz.mul hk).mul ((continuous_const.mul hz).add (continuous_const.mul hk))) hn

private def term (A : ℝ → ℝ) (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  ∫ t in 0..x, density A f D hC t

private lemma term_deriv {A : ℝ → ℝ} (hA : Continuous A) (f D : ℝ) {C : ℝ} (hC : 0 < C)
    (x : ℝ) : HasDerivAt (term A f D hC) (density A f D hC x) x := by
  have hc := density_cont hA f D hC
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma term_along {X A : ℝ → ℝ} {t i f D C z k z' k' : ℝ}
    (hi : HasDerivAt X i t) (hA : Continuous A) (hC : 0 < C) (hz : 0 < z) (hk : 0 < k)
    (he : Real.log z + Real.log k / Chart.m = f) (hc : C*z-k = C-1+D*(X t)^2)
    (he' : z'/z + k'/k/Chart.m = 0) (hc' : C*z'-k' = 2*D*X t*i) :
    HasDerivAt (fun v => term A f D hC (X v)) (A z * X t * z' / (z^2*k)) t := by
  obtain ⟨ez,ek⟩ := recover hC hz hk he hc
  have hm := Chart.m_pos
  have hd : (C*z+Chart.m*k)*z' = 2*D*X t*i*z := by
    field_simp at he'
    linear_combination he' + z * hc'
  apply ((term_deriv hA f D hC (X t)).comp t hi).congr_deriv
  unfold density
  rw [ez,ek]
  have hn : 0 < C*z + Chart.m*k := by positivity
  field_simp
  linear_combination -A z * X t * hd

private lemma p_pos : 0 < (Data.p : ℝ) := lt_trans (by norm_num) Chart.p_bounds.1
private lemma q_pos : 0 < (Data.q : ℝ) := lt_trans (by norm_num) Chart.q_bounds.1
private lemma h₁_cont : Continuous H₁ := by unfold H₁ H; fun_prop
private lemma h₂_cont : Continuous H₂ := by unfold H₂ H; fun_prop

/-- A single-valued potential for the nominal form restricted to height `f`. -/
def potential (f u w : ℝ) :=
  primitive u w - Data.g*Chart.m / Aux.Q u w +
    term H₂ f (-delta) q_pos u - term H₁ f delta p_pos w

variable {U W : ℝ → ℝ} {f t i j : ℝ}

lemma potential_cont (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t)) :
    ContinuousAt (fun s => potential f (U s) (W s)) t := by
  have hp := (primitive_deriv 0 hu hw hz.ne' hk.ne').continuousAt
  have hq := (Q_deriv hu hw).continuousAt
  have h₁ := ((term_deriv h₁_cont f delta p_pos (W t)).comp t hw).continuousAt
  have h₂ := ((term_deriv h₂_cont f (-delta) q_pos (U t)).comp t hu).continuousAt
  exact ((hp.sub (continuousAt_const.div hq hz.ne')).add h₂).sub h₁

/-- The derivative identity only requires tangency at the evaluation point. -/
theorem potential_deriv (x : ℝ) (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t))
    (hf : height (U t) (W t) = f) (hd : df (U t) (W t) i j = 0) :
    HasDerivAt (fun s => potential f (U s) (W s)) (psi x (U t) (W t) i j) t := by
  let z := Aux.Q (U t) (W t)
  let k := Aux.K (U t) (W t)
  let z' := Aux.dQ (U t) (W t) i j
  let k' := Aux.dK (U t) (W t) i j
  have e₁ : Data.p*z-k = Data.p-1+delta*(W t)^2 := by
    unfold z k delta Aux.Q Aux.K
    ring
  have e₂ : Data.q*z-k = Data.q-1+(-delta)*(U t)^2 := by
    unfold z k delta Aux.Q Aux.K
    ring
  have d₁ : Data.p*z'-k' = 2*delta*W t*j := by
    unfold z' k' delta Aux.dQ Aux.dK
    ring
  have d₂ : Data.q*z'-k' = 2*(-delta)*U t*i := by
    unfold z' k' delta Aux.dQ Aux.dK
    ring
  have h₁ := term_along hw h₁_cont p_pos hz hk hf e₁ hd d₁
  have h₂ := term_along hu h₂_cont q_pos hz hk hf e₂ hd d₂
  have hp := primitive_deriv x hu hw hz.ne' hk.ne'
  rw [hd,mul_zero,zero_add] at hp
  have hq := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_deriv hu hw) hz.ne'
  apply (((hp.sub hq).add h₂).sub h₁).congr_deriv
  simp only [dzCoeff,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma integral {g : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hu : ∀ t ∈ Icc l r, DifferentiableAt ℝ U t)
    (hw : ∀ t ∈ Icc l r, DifferentiableAt ℝ W t)
    (hp : ∀ t ∈ Icc l r, 0 < Aux.Q (U t) (W t) ∧ 0 < Aux.K (U t) (W t))
    (hf : ∀ t ∈ Icc l r, height (U t) (W t) = f)
    (hg : IntervalIntegrable g volume l r)
    (he : ∀ t ∈ Ioo l r, df (U t) (W t) (deriv U t) (deriv W t) = 0 →
      ∃ x, g t = psi x (U t) (W t) (deriv U t) (deriv W t)) :
    (∫ t in l..r, g t) = potential f (U r) (W r) - potential f (U l) (W l) := by
  have hc : ContinuousOn (fun t => potential f (U t) (W t)) (Icc l r) :=
    fun t ht => (potential_cont (hu t ht).hasDerivAt (hw t ht).hasDerivAt
      (hp t ht).1 (hp t ht).2).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr hc _ hg
  intro t ht
  have h := Ioo_subset_Icc_self ht
  have hu' := (hu t h).hasDerivAt
  have hw' := (hw t h).hasDerivAt
  obtain ⟨hq,hk⟩ := hp t h
  have hn : ∀ᶠ y in 𝓝 t, y ∈ Icc l r := Icc_mem_nhds ht.1 ht.2
  have hd := (height_deriv hu' hw' hq.ne' hk.ne').unique
    ((hasDerivAt_const t f).congr_of_eventuallyEq (hn.mono hf))
  obtain ⟨x,hx⟩ := he t ht hd
  rw [hx]
  exact potential_deriv x hu' hw' hq hk (hf t h) hd

private lemma arc_cont (hu : ContDiffAt ℝ 1 U t) (hw : ContDiffAt ℝ 1 W t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t)) :
    ContinuousAt (arcPsi U W) t := by
  have hu' := hu.continuousAt
  have hw' := hw.continuousAt
  have hi := (hu.derivWithin (m := 0) (by simp)).continuousAt
  have hj := (hw.derivWithin (m := 0) (by simp)).continuousAt
  have hq' := (Q_deriv hu.differentiableAt_one.hasDerivAt hw.differentiableAt_one.hasDerivAt).continuousAt
  have hk' := (K_deriv hu.differentiableAt_one.hasDerivAt hw.differentiableAt_one.hasDerivAt).continuousAt
  unfold arcPsi Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK
  fun_prop (disch := positivity)

theorem short {v l r : ℝ} (c : Contacts v l r) :
    (∫ x in l..r, arcPsi (arcU v) (arcW v) x) =
      potential (Chord.energy Chart.T v) (wallU r) (wallW r) -
      potential (Chord.energy Chart.T v) (wallU l) (wallW l) := by
  obtain ⟨ul,wl⟩ := c.matches ⟨le_rfl,c.ab.le⟩ c.left
  obtain ⟨ur,wr⟩ := c.matches ⟨c.ab.le,le_rfl⟩ c.right
  rw [← ul,← wl,← ur,← wr]
  refine integral c.ab.le
    (fun _ hx => (c.arc_smooth hx).1.differentiableAt_one)
    (fun _ hx => (c.arc_smooth hx).2.differentiableAt_one)
    (fun _ hx => c.arc_pos hx) (fun _ hx => c.arc_height hx) ?_ ?_
  · exact ContinuousOn.intervalIntegrable_of_Icc c.ab.le
      (fun _ hx => (arc_cont (c.arc_smooth hx).1 (c.arc_smooth hx).2
        (c.arc_pos hx).1 (c.arc_pos hx).2).continuousWithinAt)
  · intro t _ hd
    exact ⟨t,by rw [psi,hd,mul_zero,sub_zero]; rfl⟩

end Oval

variable {f v i j k : ℝ}

/-- Arbitrarily oriented level arcs have the same integral whenever
    their ordered pairs of endpoints agree. -/
theorem Curve.oval (p : Curve) (hij : i ≤ j)
    (h : ∀ s ∈ Icc i j, height (p.u s) (p.w s) = f) :
    (∫ s in i..j, p.pull s) = Oval.potential f (p.u j) (p.w j) - Oval.potential f (p.u i) (p.w i) :=
  Oval.integral hij (fun t _ => (p.u_smooth t).differentiableAt_one)
    (fun t _ => (p.w_smooth t).differentiableAt_one) (fun t _ => p.pos t)
    h (p.pull_cont.intervalIntegrable _ _) (fun t _ _ => ⟨p.x t,rfl⟩)

/-- The wall runs from the right contact to the left. Summing the two
    level pieces gives the integral from left to right on the short arc,
    even if the pieces together run the long way around the oval. -/
theorem Curve.full_integral (p : Curve) (hi : 0 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hv : 0 < v) (hv' : v ≤ 3/1000) (c : Contacts v (p.x j) (p.x i))
    (hu : p.u k = p.u 0) (hw : p.w k = p.w 0)
    (h₁ : ∀ s ∈ Icc 0 i, height (p.u s) (p.w s) = Chord.energy Chart.T v)
    (h₂ : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s) ∧
      p.x s ∈ Icc 0 (1/100))
    (h₃ : ∀ s ∈ Icc j k, height (p.u s) (p.w s) = Chord.energy Chart.T v) :
    (∫ s in 0..k, -p.pull s) = chord v := by
  have hp (s t : ℝ) : IntervalIntegrable p.pull volume s t :=
    p.pull_cont.intervalIntegrable _ _
  obtain ⟨ui,wi,_⟩ := h₂ i ⟨le_rfl,hij⟩
  obtain ⟨uj,wj,_⟩ := h₂ j ⟨hij,le_rfl⟩
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals
    (hp 0 i) (hp i k), ← intervalIntegral.integral_add_adjacent_intervals (hp i j) (hp j k),
    p.oval hi h₁,p.wall hij h₂,p.oval hjk h₃,hu,hw,ui,wi,uj,wj,
    chord_reduced hv hv' c,← c.integral]
  rw [intervalIntegral.integral_symm (p.x j) (p.x i) (f := wallPsi),
      intervalIntegral.integral_symm (p.x j) (p.x i) (f := arcPsi (arcU v) (arcW v)),
      Oval.short c]
  ring

end
end Cap75.Nominal
