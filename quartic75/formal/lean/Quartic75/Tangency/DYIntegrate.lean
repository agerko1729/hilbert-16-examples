import Quartic75.Tangency.DYBeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Integrating a finite Taylor approximation to the short chord

On the chord `|r| ≤ v` the second argument `u = v²-r²` has
absolute value at most `v²`. Thus the required Taylor degree
in `r` falls by two each time the exponent of `u` increases.
-/

namespace ChordFormula.Integrate

noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology
set_option autoImplicit false

def upper (I : ℝ → ℝ → ℝ) (v : ℝ) := ∫ r in -v..v, I r (v^2-r^2)

def coeff (b : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), Beta.weight k (n+1-k) * b (n+1-k) (2*k)

def jetCoeff (H : ℕ → ℝ → ℝ) (j k : ℕ) : ℝ :=
  iteratedDeriv k (H j) 0 / k.factorial

private def poly (b : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  ∑ i ∈ Finset.range n, b i * r^i

private def patch (b : ℕ → ℕ → ℝ) (N : ℕ) (r u : ℝ) :=
  ∑ j ∈ Finset.range N, poly (b (j+1)) (2*(N-j)) r * u^(j+1)

private lemma integral_poly (b : ℕ → ℝ) (n j : ℕ) (v : ℝ) :
    (∫ r in -v..v, poly b (2*n) r * (v^2-r^2)^j) =
      ∑ k ∈ Finset.range n, Beta.weight k j * b (2*k) * v^(2*k+2*j+1) := by
  let g := fun (i : ℕ) (r : ℝ) => b i * (r^i * (v^2-r^2)^j)
  have hg (i : ℕ) : Continuous (g i) := by unfold g; fun_prop
  simp_rw [poly, Finset.sum_mul, mul_assoc (b _)]
  change (∫ r in -v..v, ∑ i ∈ Finset.range (2*n), g i r) = _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hg i).intervalIntegrable _ _)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [g, intervalIntegral.integral_const_mul, Beta.integral_even_scaled,
      Beta.integral_odd_scaled, mul_zero, add_zero]
    ring

private lemma integral_patch (b : ℕ → ℕ → ℝ) (N : ℕ) (v : ℝ) :
    upper (patch b N) v = ∑ n ∈ Finset.range N, coeff b n * v^(2*n+3) := by
  have hg (j : ℕ) : Continuous
      (fun r : ℝ => poly (b (j+1)) (2*(N-j)) r * (v^2-r^2)^(j+1)) := by
    unfold poly
    fun_prop
  unfold upper patch
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _)]
  simp_rw [integral_poly]
  let g := fun (j k : ℕ) => Beta.weight k (j+1) * b (j+1) (2*k) * v^(2*k+2*(j+1)+1)
  change (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (N-j), g j k) = _
  rw [← Finset.sum_range_diag_flip N g]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_range_reflect (fun j => g j (n-j)) (n+1), coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [show n+1-1-k=n-k by omega, show n-(n-k)=k by omega]
  unfold g
  rw [show 2*k+2*(n-k+1)+1=2*n+3 by omega, show n-k+1=n+1-k by omega]

private lemma poly_bound (H : ℕ → ℝ → ℝ) (j n : ℕ) (h : AnalyticAt ℝ (H j) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝 0,
      |H j r - poly (jetCoeff H j) n r| ≤ C * |r|^n := by
  obtain ⟨g,hg,he⟩ := h.exists_eventuallyEq_sum_add_pow_mul n
  refine ⟨|g 0|+1, by positivity, ?_⟩
  have hb : ∀ᶠ r in 𝓝 (0 : ℝ), |g r| < |g 0| + 1 :=
    hg.continuousAt.abs.eventually_lt continuousAt_const (by linarith)
  filter_upwards [he,hb] with r er hr
  have e : H j r = poly (jetCoeff H j) n r + r^n * g r := by
    rw [er, poly, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [jetCoeff, smul_eq_mul]
    ring
  rw [e, add_sub_cancel_left, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hr.le (by positivity)

private lemma chord_uniform {P : ℝ × ℝ → Prop} (hp : ∀ᶠ x in 𝓝 (0,0), P x) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ r ∈ Icc (-v) v, P (r, v^2-r^2) := by
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with v hv ve v1
  change 0 < v at hv
  intro r hr
  apply h
  rw [Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq, sub_zero]
  have rb : |r| ≤ v := abs_le.mpr hr
  have u : 0 ≤ v^2-r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ v+r by linarith [hr.1])]
  rw [abs_of_nonneg u]
  exact ⟨lt_of_le_of_lt rb ve, by nlinarith⟩

theorem continuousOn_of_analyticAt {I : ℝ → ℝ → ℝ}
    (ha : AnalyticAt ℝ (fun x : ℝ × ℝ => I x.1 x.2) (0,0)) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, ContinuousOn (fun r => I r (v^2-r^2)) (Icc (-v) v) := by
  filter_upwards [chord_uniform ha.eventually_analyticAt] with v hv
  intro r hr
  have hp : ContinuousAt (fun z : ℝ => (z, v^2-z^2)) r := by fun_prop
  exact ((hv r hr).continuousAt.comp (f := fun z : ℝ => (z, v^2-z^2)) (x := r) hp).continuousWithinAt

private lemma patch_bound {I : ℝ → ℝ → ℝ} {H : ℕ → ℝ → ℝ} (N : ℕ)
    (hI : ∃ C : ℝ, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      |I x.1 x.2 - ∑ j ∈ Finset.range N, H (j+1) x.1 * x.2^(j+1)| ≤ C*|x.2|^(N+1))
    (hH : ∀ j : ℕ, 1 ≤ j → j ≤ N → AnalyticAt ℝ (H j) 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ r ∈ Icc (-v) v,
      |I r (v^2-r^2) - patch (jetCoeff H) N r (v^2-r^2)| ≤ D * v^(2*(N+1)) := by
  classical
  let p := fun (j : ℕ) (r : ℝ) => poly (jetCoeff H (j+1)) (2*(N-j)) r
  have bnd (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (j ∈ Finset.range N → ∀ᶠ r in 𝓝 (0:ℝ),
      |H (j+1) r - p j r| ≤ C * |r|^(2*(N-j))) := by
    by_cases hj : j ∈ Finset.range N
    · obtain ⟨C,hn,hc⟩ := poly_bound H (j+1) (2*(N-j))
        (hH (j+1) (by omega) (Finset.mem_range.mp hj))
      exact ⟨C,hn, fun _ => hc⟩
    · exact ⟨0,le_rfl,fun h => (hj h).elim⟩
  choose A hA est using bnd
  have hest : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), ∀ j ∈ Finset.range N,
      |H (j+1) x.1 - p j x.1| ≤ A j * |x.1|^(2*(N-j)) := by
    have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j ∈ Finset.range N,
        |H (j+1) r - p j r| ≤ A j * |r|^(2*(N-j)) :=
      (eventually_all_finset _).mpr est
    have hf : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝 (0,0)) (𝓝 0) := continuous_fst.tendsto (0,0)
    exact hf.eventually he
  obtain ⟨C,hC⟩ := hI
  refine ⟨|C| + ∑ j ∈ Finset.range N, A j,
    add_nonneg (abs_nonneg C) (Finset.sum_nonneg fun i _ => hA i), ?_⟩
  filter_upwards [self_mem_nhdsWithin, chord_uniform hC, chord_uniform hest] with v hv c a
  change 0 < v at hv
  intro r hr
  let u := v^2-r^2
  have hrb : |r| ≤ v := abs_le.mpr hr
  have hu : |u| ≤ v^2 := by
    unfold u
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ v+r by linarith [hr.1])]
    · nlinarith
  let R := ∑ j ∈ Finset.range N, H (j+1) r * u^(j+1)
  have hc : |I r u - R| ≤ |C| * v^(2*(N+1)) := calc
    _ ≤ C * |u|^(N+1) := c r hr
    _ ≤ |C| * (v^2)^(N+1) := by gcongr; exact le_abs_self C
    _ = _ := by rw [pow_mul]
  have ha (j : ℕ) (hj : j ∈ Finset.range N) :
      |(H (j+1) r - p j r) * u^(j+1)| ≤ A j * v^(2*(N+1)) := by
    have hnj : j < N := Finset.mem_range.mp hj
    have hpos := hA j
    calc
      _ = |H (j+1) r - p j r| * |u|^(j+1) := by rw [abs_mul, abs_pow]
      _ ≤ (A j * |r|^(2*(N-j))) * |u|^(j+1) :=
        mul_le_mul_of_nonneg_right (a r hr j hj) (by positivity)
      _ ≤ (A j * v^(2*(N-j))) * (v^2)^(j+1) := by gcongr
      _ = _ := by rw [← pow_mul, mul_assoc, ← pow_add, show 2*(N-j)+2*(j+1)=2*(N+1) by omega]
  have hh : |R - patch (jetCoeff H) N r u| ≤ (∑ j ∈ Finset.range N, A j) * v^(2*(N+1)) := by
    unfold R patch
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    simp_rw [← sub_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ha)
  rw [add_mul]
  exact (abs_sub_le _ R _).trans (add_le_add hc hh)

/-- An error bound for the integral, through every odd degree from 3 to 25. -/
theorem upper_error {I : ℝ → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
    (hc : ∀ᶠ v : ℝ in 𝓝[>] 0, ContinuousOn (fun r => I r (v^2-r^2)) (Icc (-v) v))
    (hI : ∃ C : ℝ, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      |I x.1 x.2 - ∑ j ∈ Finset.range 12, H (j+1) x.1 * x.2^(j+1)| ≤ C * |x.2|^13)
    (hH : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → AnalyticAt ℝ (H j) 0) :
    ∃ D : ℝ, ∀ᶠ v : ℝ in 𝓝[>] 0,
      |upper I v - ∑ n ∈ Finset.range 12, coeff (jetCoeff H) n * v^(2*n+3)| ≤ D * v^26 := by
  obtain ⟨D, hD, hb⟩ := patch_bound 12 hI hH
  refine ⟨2*D, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc, hb,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with v hv hi h v1
  change 0 < v at hv
  have hab : -v ≤ v := by linarith
  let p := patch (jetCoeff H) 12
  have hp : Continuous (fun r : ℝ => p r (v^2-r^2)) := by unfold p patch poly; fun_prop
  rw [← integral_patch, upper, upper,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable_of_Icc hab) (hp.intervalIntegrable _ _)]
  calc
    _ ≤ (D*v^26) * |v-(-v)| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le hab] at hr
      rw [Real.norm_eq_abs]
      exact h r ⟨hr.1.le, hr.2⟩
    _ ≤ (D*v^26) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_of_pos (by linarith)]
      linarith
    _ = 2*D*v^26 := by ring


end
end ChordFormula.Integrate
