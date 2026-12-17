import Quartic75.Tangency.DYWallChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A quantitative complex disk for the wall coordinate

The linear terms in the logarithms cancel by stationarity. Writing
log(1+u) = u + u² L(u) allows the quotient by z² to be evaluated
holomorphically through z=0.
-/
namespace ChordFormula.ComplexWall
noncomputable section
open Filter Quartic75
open scoped Topology
local notation "ξ" => Dyadic.Contact.xi
local notation "Q₀" => RealWall.Q 0
local notation "K₀" => RealWall.K 0
local notation "a" => Dyadic.Contact.a
local notation "m" => Quartic75.Chart.m

theorem xi_small : 0 < ξ ∧ ξ < 1/200 := by
  have h := Dyadic.Contact.xi_within
  have hl : (0:ℝ) < Dyadic.xiBox.lo := by
    exact_mod_cast (show 0 < Dyadic.xiBox.lo by decide +kernel)
  have hu : (Dyadic.xiBox.hi:ℝ) * 200 < Dyadic.S := by
    exact_mod_cast (show Dyadic.xiBox.hi * 200 < Dyadic.S by decide +kernel)
  refine ⟨pos_of_mul_pos_right (hl.trans_le h.1) Dyadic.S_pos.le, ?_⟩
  apply lt_of_mul_lt_mul_left _ Dyadic.S_pos.le
  linarith only [hu,h.2]

theorem Q_bounds : 932/1000 < Q₀ ∧ Q₀ ≤ 1 := by
  rw [RealWall.Q_zero, Dyadic.Contact.Q, Chart.Q_formula]
  have h := Chart.d_bounds
  constructor <;> nlinarith only [xi_small.1, xi_small.2, h.1, h.2]

theorem K_bounds : 1/10 < K₀ ∧ K₀ ≤ 1 := by
  rw [RealWall.K_zero, Dyadic.Contact.K]
  refine ⟨?_, Chart.K_upper _ _⟩
  have hq := Q_bounds.1
  rw [RealWall.Q_zero] at hq
  unfold Dyadic.Contact.Q Chart.Q Aux.Q at hq
  unfold Chart.K Aux.K
  have hp : (Data.p:ℝ) ≤ 13 := by linarith only [Chart.p_bounds.2]
  have hw : (Data.q:ℝ) ≤ 13 := by linarith only [Chart.q_bounds.2]
  nlinarith only [hq, mul_le_mul_of_nonneg_right hp (sq_nonneg (Aux.U ξ (-Data.d))),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (Aux.W ξ (-Data.d)))]

private lemma a_le : a ≤ 13 := by
  have hp : (Data.p:ℝ) ≤ 13 := by linarith only [Chart.p_bounds.2]
  have hq : (Data.q:ℝ) ≤ 13 := by linarith only [Chart.q_bounds.2]
  unfold Dyadic.Contact.a
  nlinarith only [Chart.unit_rotation, mul_le_mul_of_nonneg_right hp (sq_nonneg (Data.c:ℝ)),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (Data.e:ℝ))]

def A : ℝ := 1/Q₀
def B : ℝ := a/K₀
def s : ℝ := 2*ξ/Q₀

private lemma A_bounds : 1 ≤ A ∧ A ≤ 2 := by
  unfold A
  rw [le_div_iff₀ RealWall.Q_pos, div_le_iff₀ RealWall.Q_pos]
  constructor <;> linarith only [Q_bounds.1, Q_bounds.2]

private lemma B_bounds : 0 < B ∧ B ≤ 130 := by
  refine ⟨div_pos Dyadic.Contact.a_pos RealWall.K_pos, ?_⟩
  rw [B, div_le_iff₀ RealWall.K_pos]
  linarith only [a_le,K_bounds.1]

private lemma s_bounds : 0 < s ∧ s ≤ 11/1000 := by
  unfold s
  refine ⟨div_pos (mul_pos (by norm_num) xi_small.1) RealWall.Q_pos, ?_⟩
  rw [div_le_iff₀ RealWall.Q_pos]
  linarith only [xi_small.2,Q_bounds.1]

private lemma logRem_exists :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ z, Complex.log (1 + z) = z + z^2 * R z := by
  have h₀ : 1+(0:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by simp)
  have hf : AnalyticAt ℂ (fun z : ℂ => Complex.log (1+z)) 0 :=
    (analyticAt_const.fun_add analyticAt_id).clog h₀
  have h' : deriv (fun z : ℂ => Complex.log (1+z)) 0 = 1 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_add 1).clog h₀).deriv
  obtain ⟨R,hR,he⟩ := hf.exists_eq_sum_add_pow_mul 2
  refine ⟨R,hR,?_⟩
  intro z
  simpa [Finset.sum_range_succ, h'] using he z

private def L : ℂ → ℂ := logRem_exists.choose

private lemma L_eq (z : ℂ) : Complex.log (1+z) = z + z^2 * L z :=
  logRem_exists.choose_spec.2 z

private lemma L_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ L z := by
  by_cases h : z = 0
  · subst z
    exact logRem_exists.choose_spec.1.differentiableAt
  have he : L =ᶠ[𝓝 z] fun x => (Complex.log (1+x)-x) / x^2 := by
    filter_upwards [eventually_ne_nhds h] with x hx
    rw [L_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  have hl := Complex.mem_slitPlane_of_norm_lt_one hz
  have hh := pow_ne_zero 2 h
  fun_prop

private lemma L_norm_ne {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 1/2) : ‖L z‖ ≤ 1 := by
  have h := Complex.norm_log_one_add_sub_self_le (show ‖z‖ < 1 by linarith)
  rw [L_eq, add_sub_cancel_left, norm_mul, norm_pow] at h
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)]
    linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

private lemma L_norm {z : ℂ} (hz : ‖z‖ < 1/2) : ‖L z‖ ≤ 1 := by
  by_cases hn : z = 0
  · subst z
    have ht := (L_diff (show ‖(0:ℂ)‖ < 1 by norm_num)).continuousAt.norm
    apply le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin, (continuousAt_id.norm.eventually
      (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds] with w hw h₁
    exact L_norm_ne hw h₁
  exact L_norm_ne hn hz

private def V (t c : ℝ) (z : ℂ) : ℂ := t - c*z
private def R (t c : ℝ) (z : ℂ) : ℂ := V t c z ^ 2 * L (z * V t c z)

private lemma V_le (t c : ℝ) (z : ℂ) : ‖V t c z‖ ≤ |t| + |c| * ‖z‖ := by
  unfold V
  simpa using norm_sub_le (t:ℂ) ((c:ℂ)*z)

private lemma VQ {z : ℂ} (hz : ‖z‖ < 2/1000) : ‖V (-s) A z‖ ≤ 1/50 := by
  apply (V_le _ _ z).trans
  rw [abs_neg,abs_of_pos s_bounds.1,abs_of_pos (by linarith only [A_bounds.1] : 0 < A)]
  linarith only [s_bounds.2, hz, mul_le_mul_of_nonneg_right A_bounds.2 (norm_nonneg z)]

private lemma VK {z : ℂ} (hz : ‖z‖ < 2/1000) : ‖V (m*s) B z‖ ≤ 9 := by
  apply (V_le _ _ z).trans
  rw [abs_of_pos (mul_pos Chart.m_pos s_bounds.1),abs_of_pos B_bounds.1]
  linarith only [s_bounds.2, hz, mul_le_mul_of_nonneg_right Chart.m_bounds.2.le s_bounds.1.le,
    mul_le_mul_of_nonneg_right B_bounds.2 (norm_nonneg z)]

private lemma near {z : ℂ} (hz : ‖z‖ < 2/1000) {t c : ℝ}
    (h : ‖V t c z‖ ≤ 9) : ‖z * V t c z‖ < 1/2 := by
  rw [norm_mul]
  linarith only [hz, mul_le_mul_of_nonneg_left h (norm_nonneg z)]

private lemma R_diff {z : ℂ} (hz : ‖z‖ < 2/1000) {t c : ℝ} (hv : ‖V t c z‖ ≤ 9) :
    DifferentiableAt ℂ (R t c) z := by
  have h := L_diff ((near hz hv).trans (by norm_num))
  have h' : DifferentiableAt ℂ (V t c) z := by unfold V; fun_prop
  exact (h'.fun_pow 2).fun_mul (h.comp z (differentiableAt_id.fun_mul h'))

private lemma R_bound {z : ℂ} (hz : ‖z‖ < 2/1000) {t c v : ℝ} (hv : ‖V t c z‖ ≤ v)
    (h : v ≤ 9) : ‖R t c z‖ ≤ v^2 := by
  rw [R, norm_mul, norm_pow]
  calc
    _ ≤ v^2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv _)
      (L_norm (near hz (hv.trans h))) (norm_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _

def beta (z : ℂ) := (A:ℂ) - R (-s) A z + ((B:ℂ) - R (m*s) B z) / (m:ℂ)
def F (z : ℂ) := Complex.exp (-Complex.log (beta z) / 2)

theorem beta_diff {z : ℂ} (hz : ‖z‖ < 2/1000) : DifferentiableAt ℂ beta z := by
  have hq := R_diff hz ((VQ hz).trans (by norm_num))
  have hk := R_diff hz (VK hz)
  unfold beta
  fun_prop

theorem beta_re {z : ℂ} (hz : ‖z‖ < 2/1000) : 1/2 < (beta z).re := by
  have hq := (Complex.re_le_norm _).trans (R_bound hz (VQ hz) (by norm_num))
  have hk := (Complex.re_le_norm _).trans (R_bound hz (VK hz) le_rfl)
  have ht : -(1/4:ℝ) < (B - (R (m*s) B z).re) / m := by
    rw [lt_div_iff₀ Chart.m_pos]
    linarith only [B_bounds.1, hk, Chart.m_bounds.1]
  simp only [beta, Complex.add_re, Complex.sub_re, Complex.ofReal_re,Complex.div_ofReal_re]
  linarith only [A_bounds.1,hq,ht]

theorem F_diff {z : ℂ} (hz : ‖z‖ < 2/1000) : DifferentiableAt ℂ F z := by
  have h : beta z ∈ Complex.slitPlane := Or.inl ((by norm_num : (0:ℝ)<1/2).trans (beta_re hz))
  have h' := (beta_diff hz).clog h
  unfold F
  fun_prop

theorem F_bound {z : ℂ} (hz : ‖z‖ < 2/1000) : ‖F z‖ ≤ 2 := by
  have hb := (beta_re hz).trans_le (Complex.re_le_norm _)
  have hn : beta z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans hb)
  have he : F z ^ 2 = (beta z)⁻¹ := by
    rw [F, pow_two, ← Complex.exp_add, add_halves, Complex.exp_neg, Complex.exp_log hn]
  have hr := congrArg norm he
  rw [norm_pow, norm_inv] at hr
  have h : ‖beta z‖⁻¹ < 2 := by
    rw [← one_div, div_lt_iff₀ (norm_pos_iff.mpr hn)]
    linarith
  nlinarith only [h,hr]

private lemma Q_ratio (y : ℝ) :
    1 + (y:ℂ)*V (-s) A y = (RealWall.Q y / Q₀ : ℝ) := by
  have h : 1 + y*(-s-A*y) = RealWall.Q y / Q₀ := by
    rw [RealWall.Q_quad y, s, A]
    field_simp [RealWall.Q_pos.ne']
    ring
  rw [← h]
  simp [V]

private lemma K_ratio (y : ℝ) :
    1 + (y:ℂ)*V (m*s) B y = (RealWall.K y / K₀ : ℝ) := by
  have hx := Dyadic.Contact.xi_stationary
  unfold Dyadic.Contact.R at hx
  rw [← RealWall.Q_zero, ← RealWall.K_zero] at hx
  have h : 1 + y*(m*s-B*y) = RealWall.K y / K₀ := by
    rw [RealWall.K_quad y, s, B]
    field_simp [RealWall.Q_pos.ne',RealWall.K_pos.ne']
    linear_combination -2*y*hx
  rw [← h]
  simp [V]

private lemma ratio_pos {u : ℂ} (hu : ‖u‖ < 1/2) {x : ℝ} (h : 1 + u = (x:ℂ)) : 0 < x := by
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hh
  have hv := Complex.re_le_norm (-u)
  rw [norm_neg, Complex.neg_re] at hv
  linarith

theorem real_pos {y : ℝ} (hy : |y| < 2/1000) : 0 < RealWall.Q y ∧ 0 < RealWall.K y := by
  have hz : ‖(y:ℂ)‖ < 2/1000 := by simpa using hy
  have hq := ratio_pos (near hz ((VQ hz).trans (by norm_num))) (Q_ratio y)
  have hk := ratio_pos (near hz (VK hz)) (K_ratio y)
  rw [lt_div_iff₀ RealWall.Q_pos, zero_mul] at hq
  rw [lt_div_iff₀ RealWall.K_pos, zero_mul] at hk
  exact ⟨hq,hk⟩

private lemma log_eq (t c : ℝ) (z : ℂ) :
    Complex.log (1 + z * V t c z) = z*(t:ℂ) - z^2*((c:ℂ) - R t c z) := by
  rw [L_eq]
  unfold R V
  ring

theorem beta_height {y : ℝ} (hy : |y| < 2/1000) :
    (y:ℂ)^2 * beta y = (Chart.T - RealWall.height y : ℝ) := by
  have hq := (real_pos hy).1
  have hk := (real_pos hy).2
  have he : RealWall.height y - Chart.T =
      Real.log (RealWall.Q y / Q₀) + Real.log (RealWall.K y / K₀) / m := by
    rw [← RealWall.height_zero, Real.log_div hq.ne' RealWall.Q_pos.ne',
      Real.log_div hk.ne' RealWall.K_pos.ne']
    unfold RealWall.height Dyadic.Contact.height RealWall.Q RealWall.K
    ring
  rw [← neg_sub, he, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_log (div_pos hq RealWall.Q_pos).le,
    Complex.ofReal_log (div_pos hk RealWall.K_pos).le, ← Q_ratio, ← K_ratio,
    log_eq, log_eq, beta, Complex.ofReal_neg, Complex.ofReal_mul]
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast Chart.m_pos.ne'
  field_simp
  ring

private lemma beta_real_ne {y : ℝ} (hy : |y| < 2/1000) (hn : y ≠ 0) :
    beta y = (RealWall.beta y:ℂ) := by
  have h := beta_height hy
  rw [RealWall.height_eq, sub_sub_cancel, Complex.ofReal_mul, Complex.ofReal_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)) h

theorem beta_real {y : ℝ} (hy : |y| < 2/1000) : beta y = (RealWall.beta y:ℂ) := by
  by_cases hn : y = 0
  · subst y
    have h₁ : ContinuousAt (fun y : ℝ => beta (y:ℂ)) 0 :=
      (beta_diff (show ‖((0:ℝ):ℂ)‖ < 2/1000 by norm_num)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    have h₂ : ContinuousAt (fun y : ℝ => (RealWall.beta y:ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp RealWall.beta_analytic.continuousAt
    have h : (fun y : ℝ => beta (y:ℂ)) =ᶠ[𝓝[≠] (0:ℝ)] fun y => (RealWall.beta y:ℂ) := by
      filter_upwards [self_mem_nhdsWithin, (continuousAt_id.abs.eventually
        (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds] with x hx hx'
      exact beta_real_ne hx' hx
    exact tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
      (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  exact beta_real_ne hy hn

theorem real_beta_pos {y : ℝ} (hy : |y| < 2/1000) : 0 < RealWall.beta y := by
  have h := beta_re (show ‖(y:ℂ)‖ < 2/1000 by simpa using hy)
  rw [beta_real hy, Complex.ofReal_re] at h
  linarith

theorem F_real {y : ℝ} (hy : |y| < 2/1000) : F (y:ℂ) = ((RealWall.root y)⁻¹ : ℝ) := by
  rw [F, beta_real hy, ← Complex.ofReal_log (real_beta_pos hy).le, RealWall.root,
    ← Real.exp_neg, Complex.ofReal_exp]
  push_cast
  rw [neg_div]

theorem F_pos {y : ℝ} (hy : |y| < 2/1000) : 0 < (F (y:ℂ)).re := by
  rw [F_real hy, Complex.ofReal_re]
  exact inv_pos.mpr (RealWall.root_pos _)

theorem F_height {y : ℝ} (hy : |y| < 2/1000) :
    RealWall.height y = Chart.T - (y / (F (y:ℂ)).re)^2 := by
  have h : RealWall.root y ^ 2 = RealWall.beta y := by
    rw [RealWall.root, pow_two, ← Real.exp_add, add_halves, Real.exp_log (real_beta_pos hy)]
  rw [F_real hy, Complex.ofReal_re, div_inv_eq_mul, mul_pow, h, RealWall.height_eq]


end
end ChordFormula.ComplexWall
