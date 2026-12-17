import Quartic75.Late.LLData
import Quartic75.Flow.LMPolarDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The removable singularity of the chord coordinate at the turn -/
namespace LateChord
noncomputable section
open Quartic75 Function Filter
open Dyadic.ChordForm (delta)
open scoped Topology
set_option autoImplicit false

private def weight (x : ℝ) := Real.exp (-Chart.m*Real.log (1-x))

private lemma weight_smooth : AnalyticAt ℝ weight 0 := by
  unfold weight
  fun_prop (disch := norm_num)

private lemma weight_D : deriv weight 0 = Chart.m := by
  have h := ((((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id _)).log
    (by norm_num)).const_mul (-Chart.m)).exp
  change HasDerivAt weight _ 0 at h
  simpa using h.deriv

private lemma sec_zero : AnalyticAt ℝ sec 0 := by
  obtain ⟨g,hg,he⟩ := weight_smooth.exists_eq_sum_add_pow_mul 2
  have hw (s : ℝ) : 1/J s = 1 + Chart.m*s^2 + (s^2)^2 * g (s^2) := by
    have h := he (s^2)
    have h₀ : weight 0 = 1 := by simp [weight]
    simp [Finset.sum_range_succ,h₀,weight_D] at h
    rw [J,one_div,←Real.exp_neg,←neg_mul]
    change weight (s^2) = _
    linarith only [h]
  have e : sec = fun s => Chart.m+s^2*g (s^2) := by
    funext s
    unfold sec
    split_ifs with hs
    · simp [hs]
    · rw [hw]
      field_simp
      ring
  rw [e]
  have hh : AnalyticAt ℝ (fun s : ℝ => g (s^2)) 0 := by
    have hz : AnalyticAt ℝ g ((0:ℝ)^2) := by simpa using hg
    exact hz.comp (f := fun s : ℝ => s^2) (by fun_prop)
  exact analyticAt_const.fun_add ((analyticAt_id.fun_pow 2).fun_mul hh)

theorem delta_bounds : 11 ≤ delta ∧ delta ≤ 12 := by
  unfold delta
  constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2,Chart.q_bounds.1,Chart.q_bounds.2]

theorem k_always_pos (l s : ℝ) : 0 < k l s := div_pos (tau_pos l) (J_pos s)

theorem sec_mul (s : ℝ) : s^2*sec s = 1/J s-1 := by
  unfold sec
  split_ifs with hs
  · simp [hs,J]
  · exact mul_div_cancel₀ _ (pow_ne_zero _ hs)

namespace Inside
variable {l s : ℝ} (h : Inside l s)
include h

theorem base : 89/100 < 1-s^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg s) h.range.le 2
  rw [sq_abs] at hh
  linarith

theorem J_one : J s ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le
    (Real.log_nonpos (by linarith only [h.base]) (by linarith only [sq_nonneg s]))

theorem sec_nonneg : 0 ≤ sec s := by
  unfold sec
  split_ifs
  · exact Chart.m_pos.le
  · exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (J_pos s)).mpr (by simpa using h.J_one)))
      (sq_nonneg _)

theorem sec_smooth : ContDiffAt ℝ 2 sec s := by
  by_cases hs : s = 0
  · rw [hs]; exact sec_zero.contDiffAt
  have hn : 1-s^2 ≠ 0 := by linarith only [h.base]
  have hd : ContDiffAt ℝ 2 (fun t : ℝ => (1/J t-1)/t^2) s := by
    unfold J
    fun_prop (disch := positivity)
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hs] with t ht
  rw [sec,if_neg ht]

theorem z_range : 81/100 ≤ z l s ∧ z l s ≤ 1 := by
  unfold z
  have hh := h.turn
  constructor
  · linarith only [mul_le_mul hh.1.le h.base.le (by norm_num) (by linarith only [hh.1])]
  · linarith only [hh.2,mul_nonneg (show 0 ≤ r l by linarith only [hh.1]) (sq_nonneg s)]

theorem z_lower : 1/2 < z l s := by linarith only [h.z_range.1]
theorem z_pos : 0 < z l s := by linarith only [h.z_lower]
omit h in
theorem k_pos (_h : Inside l s) : 0 < k l s := k_always_pos l s

private theorem Vr : 1/4 ≤ ((Data.q:ℝ)*r l+tau l*sec s)/delta := by
  rw [le_div_iff₀ Dyadic.ChordForm.delta_pos,qr]
  linarith only [tau_pos l,Chart.q_bounds.1,delta_bounds.2,mul_nonneg (tau_pos l).le h.sec_nonneg]

private theorem Dr : 1/100 ≤ (1-(Data.p:ℝ)+(Data.p:ℝ)*z l s-k l s)/delta := by
  rw [le_div_iff₀ Dyadic.ChordForm.delta_pos]
  have hp := mul_le_mul Chart.p_bounds.2.le (show 1-z l s ≤ 19/100 by linarith only [h.z_range.1])
    (sub_nonneg.mpr h.z_range.2) (by norm_num)
  linarith only [hp,h.kval,delta_bounds.2]

theorem V_sq : (V l s)^2 = ((Data.q:ℝ)*r l+tau l*sec s)/delta :=
  Real.sq_sqrt (le_trans (by norm_num) h.Vr)

theorem D_sq : (D l s)^2 = (1-(Data.p:ℝ)+(Data.p:ℝ)*z l s-k l s)/delta :=
  Real.sq_sqrt (le_trans (by norm_num) h.Dr)

theorem V_lower : 1/2 ≤ V l s := by
  apply (sq_le_sq₀ (by norm_num) (show 0 ≤ V l s from Real.sqrt_nonneg _)).mp
  rw [h.V_sq]; linarith only [h.Vr]

theorem D_lower : 1/10 ≤ D l s := by
  apply (sq_le_sq₀ (by norm_num) (show 0 ≤ D l s from Real.sqrt_nonneg _)).mp
  rw [h.D_sq]; linarith only [h.Dr]

theorem U_sq : (U l s)^2 = ((Data.q:ℝ)*(1-z l s)-1+k l s)/delta := by
  rw [U,mul_pow,h.V_sq,←mul_div_assoc]
  congr 1
  unfold z k
  linear_combination tau l * (sec_mul s) + qr l

theorem W_sq : (W l s)^2 = (1-(Data.p:ℝ)*(1-z l s)-k l s)/delta := by
  rw [W,neg_sq,h.D_sq]; ring

theorem coords : |U l s| ≤ 1 ∧ |W l s| ≤ 1 := by
  have hh : (U l s)^2+(W l s)^2=1-z l s := by
    rw [h.U_sq,h.W_sq,←add_div,div_eq_iff Dyadic.ChordForm.delta_pos.ne']
    unfold delta
    ring
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [hh,h.z_pos,sq_nonneg (U l s),sq_nonneg (W l s)]

theorem U_smooth : ContDiffAt ℝ 2 (uncurry U) (l,s) := by
  have hs : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => sec p.2) (l,s) :=
    h.sec_smooth.comp (l,s) contDiffAt_snd
  have hq : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      ((Data.q:ℝ)*r p.1+tau p.1*sec p.2)/delta) (l,s) := by
    unfold r tau
    fun_prop
  exact contDiffAt_snd.mul (hq.sqrt (by linarith only [h.Vr]))

theorem W_smooth : ContDiffAt ℝ 2 (uncurry W) (l,s) := by
  have hn : 1-s^2 ≠ 0 := by linarith only [h.base]
  have hz : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      (1-(Data.p:ℝ)+(Data.p:ℝ)*z p.1 p.2-k p.1 p.2)/delta) (l,s) := by
    unfold z r k J tau
    fun_prop (disch := positivity)
  exact (hz.sqrt (by linarith only [h.Dr])).neg

theorem U_diff : DifferentiableAt ℝ (U l) s :=
  (Cap75.d2_has (h.U_smooth.differentiableAt (by norm_num))).differentiableAt

theorem W_diff : DifferentiableAt ℝ (W l) s :=
  (Cap75.d2_has (h.W_smooth.differentiableAt (by norm_num))).differentiableAt

theorem F_smooth : ContDiffAt ℝ 2 (uncurry F) (l,s) := by
  have hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2) (l,s) := h.U_smooth
  have hw : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => W p.1 p.2) (l,s) := h.W_smooth
  have hz : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => z p.1 p.2) (l,s) := by unfold z r tau; fun_prop
  have hn : 1-s^2 ≠ 0 := by linarith only [h.base]
  have hp := h.z_pos
  change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (l,s)
  unfold F r tau J Dyadic.ChordForm.H₁ Dyadic.ChordForm.H₂ Dyadic.ChordForm.H
  fun_prop (disch := positivity)

end Inside
end
end LateChord
