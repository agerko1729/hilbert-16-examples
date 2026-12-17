import Quartic75.Medium.MCBrackets
import Quartic75.Medium.LNNominalSigns
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Transferring four sign changes from wall abscissas to heights

A secant estimate and a Lipschitz bound give slope margins for I.
The height is a local coordinate at each point of the right interval.
The inverse function theorem transfers differentiability as well as
the slope bound to the test in the scaled deficit.
-/

namespace MidChord
noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option exponentiation.threshold 512

theorem label (b : ℝ) : Mid75.Nominal.test (h b) = I b := by
  unfold Mid75.Nominal.test Mid75.a h I v
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3000)]
  congr 1
  ring

private theorem h_strict {b : ℝ} (hb : b ∈ right) : HasStrictDerivAt h (deriv h b) b := by
  have hi : b ∈ Icc (0:ℝ) (1/100) := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  obtain ⟨hz,hk⟩ := Dyadic.ChordForm.admissible hi.1 hi.2
  have hq' : ContDiffAt ℝ 1 Dyadic.Contact.Q b := by
    unfold Dyadic.Contact.Q Quartic75.Chart.Q Quartic75.Aux.Q Quartic75.Aux.U Quartic75.Aux.W
    fun_prop
  have hk' : ContDiffAt ℝ 1 Dyadic.Contact.K b := by
    unfold Dyadic.Contact.K Quartic75.Chart.K Quartic75.Aux.K Quartic75.Aux.U Quartic75.Aux.W
    fun_prop
  have hf : ContDiffAt ℝ 1 f b := (hq'.log hz.ne').add ((hk'.log hk.ne').div_const _)
  have hh : ContDiffAt ℝ 1 h b := contDiffAt_const.mul (contDiffAt_const.sub hf)
  exact hh.hasStrictDerivAt (by simp)

/-- These estimates on the entire right interval are independent of
    the four rational pairs. -/
structure TransferEstimates : Prop where
  range : ∀ {b}, b ∈ right → 2/1000 < h b ∧ h b < 37
  slope : ∀ {b}, b ∈ right → 1 ≤ deriv h b ∧ deriv h b ≤ 10^6
  diff : ∀ {b}, b ∈ right → DifferentiableAt ℝ I b
  lip : ∀ {b c}, b ∈ right → c ∈ right → |deriv I b-deriv I c| ≤ 10^50*|b-c|

variable (e : TransferEstimates)

include e in
theorem TransferEstimates.mono : StrictMonoOn h right := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun b hb => (h_strict hb).hasDerivAt.continuousAt.continuousWithinAt)
  exact fun b hb => lt_of_lt_of_le zero_lt_one (e.slope (interior_subset hb)).1

include e in
theorem TransferEstimates.dlabel {b : ℝ} (hb : b ∈ right) :
    HasDerivAt Mid75.Nominal.test (deriv I b / deriv h b) (h b) := by
  have hd := h_strict hb
  have hn := (lt_of_lt_of_le zero_lt_one (e.slope hb).1).ne'
  let g := hd.localInverse h (deriv h b) b hn
  have hg : g (h b) = b := (hd.eventually_left_inverse hn).self_of_nhds
  have hi : HasDerivAt I (deriv I b) (g (h b)) := by rw [hg]; exact (e.diff hb).hasDerivAt
  have ht : Mid75.Nominal.test =ᶠ[𝓝 (h b)] I ∘ g := by
    filter_upwards [hd.eventually_right_inverse hn] with t ht
    change h (g t) = t at ht
    exact (congrArg Mid75.Nominal.test ht.symm).trans (label _)
  rw [div_eq_mul_inv]
  exact (hi.comp (h b) (hd.to_localInverse hn).hasDerivAt).congr_of_eventuallyEq ht

namespace Brackets
variable (q : Brackets) (j : Fin 4)

private theorem subset : Icc (q.lo j) (q.hi j) ⊆ right :=
  Icc_subset_Ioo (q.mem_lo j).1 (q.mem_hi j).2

include e in
/-- The finite difference exceeds 2e-192 over a width at most 1e-124.
    The derivative varies there by at most 1e-74. -/
theorem slope_b (b : ℝ) (hb : b ∈ Icc (q.lo j) (q.hi j)) : 1/10^68 < |deriv I b| := by
  have hm := q.ordered j
  have hw := q.width j
  have hsep : 2/10^192 < |I (q.hi j) - I (q.lo j)| := by
    have ha := le_abs_self (q.sign j * (I (q.hi j) - I (q.lo j)))
    rw [abs_mul,q.abs_sign,one_mul,mul_sub] at ha
    linarith only [q.neg j,q.pos j,ha]
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope I hm
    (fun x hx => (e.diff (q.subset j hx)).continuousAt.continuousWithinAt)
    (fun x hx => (e.diff (q.subset j (Ioo_subset_Icc_self hx))).differentiableWithinAt)
  have hr : 2/10^68 < |deriv I c| := by
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hm)]
    apply (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    linarith only [hw,hsep]
  have ha : |c-b| ≤ 1/10^124 := abs_le.mpr
    ⟨by linarith only [hc.1,hb.2,hw],by linarith only [hc.2,hb.1,hw]⟩
  have hd := e.lip (q.subset j (Ioo_subset_Icc_self hc)) (q.subset j hb)
  have ht := abs_sub_abs_le_abs_sub (deriv I c) (deriv I b)
  linarith only [ha,hd,ht,hr]

include e in
theorem slope_h {u : ℝ} (hu : u ∈ Icc (h (q.lo j)) (h (q.hi j))) :
    1/10^74 < |deriv Mid75.Nominal.test u| := by
  have hc : ContinuousOn h (Icc (q.lo j) (q.hi j)) :=
    fun b hb => (h_strict (q.subset j hb)).hasDerivAt.continuousAt.continuousWithinAt
  obtain ⟨b,hb,rfl⟩ := intermediate_value_Icc (q.ordered j).le hc hu
  have hb' := q.subset j hb
  have hp : 0 < deriv h b := lt_of_lt_of_le zero_lt_one (e.slope hb').1
  rw [(e.dlabel hb').deriv,abs_div,abs_of_pos hp]
  apply (lt_div_iff₀ hp).mpr
  linarith only [(e.slope hb').2,q.slope_b e j b hb]

def relabel : Mid75.WindowData where
  lo j := h (q.lo j)
  hi j := h (q.hi j)
  sign := q.sign
  abs_sign := q.abs_sign
  windows j := ⟨(e.range (q.mem_lo j)).1,e.mono (q.mem_lo j) (q.mem_hi j) (q.ordered j),
    (e.range (q.mem_hi j)).2⟩
  separated hjk := e.mono (q.mem_hi _) (q.mem_lo _) (q.separated hjk)
  left j := by rw [label]; exact (q.neg j).trans (by norm_num)
  right j := by rw [label]; exact lt_trans (by norm_num) (q.pos j)
  slope j _ hu := lt_trans (by norm_num) (q.slope_h e j hu)

#print axioms relabel
end Brackets
end
end MidChord

