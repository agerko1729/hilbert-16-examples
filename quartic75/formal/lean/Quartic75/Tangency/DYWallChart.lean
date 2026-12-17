import Quartic75.Tangency.DYBox
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The real analytic signed coordinate at the central wall tangency

All arguments of Q, K and height are offsets from the contact abscissa.
The inverse sends ±v to the offsets of the two chord endpoints.
-/
namespace ChordFormula.RealWall
noncomputable section
open Filter Quartic75
open scoped Topology
local notation "ξ" => Dyadic.Contact.xi

def Q (y : ℝ) := Dyadic.Contact.Q (ξ + y)
def K (y : ℝ) := Dyadic.Contact.K (ξ + y)
def height (y : ℝ) := Dyadic.Contact.height (ξ + y)

theorem Q_zero : Q 0 = Dyadic.Contact.Q ξ := by simp [Q]
theorem K_zero : K 0 = Dyadic.Contact.K ξ := by simp [K]
theorem height_zero : height 0 = Chart.T := by simp [height, Dyadic.Contact.xi_height]

theorem Q_quad (y : ℝ) : Q y = Q 0 + (-2*ξ) * y + (-1) * y^2 := by
  simp only [Q, Dyadic.Contact.Q, Chart.Q_formula]
  ring

theorem K_quad (y : ℝ) :
    K y = K 0 + (2*(Dyadic.Contact.b-Dyadic.Contact.a*ξ)) * y +
      (-Dyadic.Contact.a) * y^2 := by
  unfold K Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W Dyadic.Contact.a Dyadic.Contact.b
  ring

theorem Q_pos : 0 < Q 0 := Q_zero.symm ▸ Dyadic.Contact.xi_Q
theorem K_pos : 0 < K 0 := K_zero.symm ▸ Dyadic.Contact.xi_K

theorem Q_analytic (y : ℝ) : AnalyticAt ℝ Q y := by
  rw [funext Q_quad]
  fun_prop

theorem K_analytic (y : ℝ) : AnalyticAt ℝ K y := by
  rw [funext K_quad]
  fun_prop

theorem height_analytic : AnalyticAt ℝ height 0 :=
  ((Q_analytic 0).log Q_pos).fun_add (((K_analytic 0).log K_pos).div_const)

private def curvature : ℝ := 1 / Q 0 + Dyadic.Contact.a / (K 0 * Chart.m)

private lemma curvature_pos : 0 < curvature := by
  have hq := Q_pos
  have hk := K_pos
  have hm := Chart.m_pos
  have ha := Dyadic.Contact.a_pos
  unfold curvature
  positivity

private lemma majorant : ∀ᶠ y : ℝ in 𝓝 0, height y ≤ Chart.T - y^2 * curvature := by
  filter_upwards [(Q_analytic 0).continuousAt.eventually (lt_mem_nhds Q_pos),
    (K_analytic 0).continuousAt.eventually (lt_mem_nhds K_pos)] with y hq hk
  have h := Dyadic.Contact.majorant Dyadic.Contact.xi_Q Dyadic.Contact.xi_K
    Dyadic.Contact.xi_stationary hq hk
  simpa only [height, curvature, Q_zero, K_zero, Dyadic.Contact.xi_height,
    add_sub_cancel_left] using h

theorem derivative_zero : deriv height 0 = 0 := by
  have h : IsLocalMax height 0 := by
    filter_upwards [majorant] with y hy
    rw [height_zero]
    exact hy.trans (sub_le_self _ (mul_nonneg (sq_nonneg _) curvature_pos.le))
  exact h.deriv_eq_zero

private lemma beta_exists :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ ∀ y, height y = Chart.T - y^2 * b y := by
  obtain ⟨b, ha, hb⟩ := height_analytic.exists_eq_sum_add_pow_mul 2
  refine ⟨fun y => -b y, ha.fun_neg, ?_⟩
  intro y
  simpa [Finset.sum_range_succ, height_zero, derivative_zero] using hb y

def beta : ℝ → ℝ := beta_exists.choose

theorem beta_analytic : AnalyticAt ℝ beta 0 := beta_exists.choose_spec.1

theorem height_eq (y : ℝ) : height y = Chart.T - y^2 * beta y :=
  beta_exists.choose_spec.2 y

theorem beta_pos : 0 < beta 0 := by
  apply lt_of_lt_of_le curvature_pos
  apply ge_of_tendsto (beta_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))
  filter_upwards [majorant.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hn
  rw [height_eq] at hy
  exact le_of_mul_le_mul_left ((sub_le_sub_iff_left _).mp hy) (sq_pos_of_ne_zero hn)

/-- A positive branch of the square root, defined analytically at contact. -/
def root (y : ℝ) := Real.exp (Real.log (beta y) / 2)

theorem root_pos (y : ℝ) : 0 < root y := Real.exp_pos _

theorem root_analytic : AnalyticAt ℝ root 0 := by
  unfold root
  exact analyticAt_rexp.comp ((beta_analytic.log beta_pos).div_const)

theorem root_sq : ∀ᶠ y in 𝓝 0, root y ^ 2 = beta y := by
  filter_upwards [beta_analytic.continuousAt.eventually (lt_mem_nhds beta_pos)] with y hy
  rw [root, pow_two, ← Real.exp_add, add_halves, Real.exp_log hy]

def parameter (y : ℝ) := y * root y

theorem parameter_zero : parameter 0 = 0 := by simp [parameter]

theorem parameter_analytic : AnalyticAt ℝ parameter 0 :=
  analyticAt_id.fun_mul root_analytic

theorem parameter_deriv : deriv parameter 0 = root 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).fun_mul root_analytic.differentiableAt.hasDerivAt
  simpa [parameter] using h.deriv

private lemma parameter_nonzero : deriv parameter 0 ≠ 0 := by
  rw [parameter_deriv]
  exact (root_pos _).ne'

def inverse : ℝ → ℝ :=
  parameter_analytic.hasStrictDerivAt.localInverse _ _ _ parameter_nonzero

theorem inverse_analytic : AnalyticAt ℝ inverse 0 := by
  simpa only [parameter_zero] using parameter_analytic.analyticAt_localInverse parameter_nonzero

theorem left_inverse : ∀ᶠ y in 𝓝 0, inverse (parameter y) = y :=
  parameter_analytic.hasStrictDerivAt.eventually_left_inverse parameter_nonzero

theorem right_inverse : ∀ᶠ r in 𝓝 0, parameter (inverse r) = r := by
  simpa only [parameter_zero] using
    parameter_analytic.hasStrictDerivAt.eventually_right_inverse parameter_nonzero

theorem inverse_zero : inverse 0 = 0 := by
  simpa only [parameter_zero] using left_inverse.self_of_nhds

theorem inverse_deriv_pos : ∀ᶠ r in 𝓝 0, 0 < deriv inverse r := by
  have h := (parameter_analytic.hasStrictDerivAt.to_localInverse parameter_nonzero).hasDerivAt
  have h' : deriv inverse 0 = (deriv parameter 0)⁻¹ := by
    simpa only [parameter_zero] using h.deriv
  have hp : 0 < deriv inverse 0 := by rw [h', parameter_deriv]; exact inv_pos.mpr (root_pos _)
  exact inverse_analytic.deriv.continuousAt.eventually (lt_mem_nhds hp)

theorem inverse_sign : ∀ᶠ r in 𝓝 0,
    (0 < inverse r ↔ 0 < r) ∧ (inverse r < 0 ↔ r < 0) := by
  filter_upwards [right_inverse] with r hr
  have hp := root_pos (inverse r)
  unfold parameter at hr
  have hh : 0 < -inverse r * root (inverse r) ↔ 0 < -inverse r :=
    mul_pos_iff_of_pos_right hp
  rw [neg_mul, hr, neg_pos, neg_pos] at hh
  exact ⟨by rw [← mul_pos_iff_of_pos_right hp, hr], hh.symm⟩

theorem height_inverse : ∀ᶠ r in 𝓝 0, height (inverse r) = Chart.T - r^2 := by
  have h : Tendsto inverse (𝓝 0) (𝓝 0) := by
    simpa only [inverse_zero] using inverse_analytic.continuousAt.tendsto
  filter_upwards [h.eventually root_sq, right_inverse] with r he hr
  rw [height_eq, ← he, ← mul_pow, ← parameter, hr]


end
end ChordFormula.RealWall
