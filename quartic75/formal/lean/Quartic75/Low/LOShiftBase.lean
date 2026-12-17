import Quartic75.Low.LOEnd
import Quartic75.Low.LOBase

/-!
# Cauchy's mean value theorem for the displacement on the ellipse
The ratio of derivatives cancels a common power of Q at an
intermediate point in the same thin strip.
-/
namespace LowChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

variable {t F : ℝ} {j : Bool}

def z0 (i : Bool) (t : ℝ) := Q t - K t/C i
def ratio (i : Bool) (t : ℝ) := (z0 i t/Q t)^(Chart.m-1:ℝ)
def factor (i : Bool) (t : ℝ) :=
  Q t*ratio i t*(a i+b i*z0 i t+c i*(z0 i t)^2+beta i*(z0 i t)^2)
def push (t : ℝ) := (Chart.m-1)*Q' t*core t+Q t*core' t +
  factor true t*(Data.c:ℝ)-factor false t*(Data.e:ℝ)

theorem z0_eq (i : Bool) (t : ℝ) : z0 i t = B i (X i t) := by
  have hn := (C_pos i).ne'
  rw [z0,B_eq,eq_div_iff hn,sub_mul,div_mul_cancel₀ _ hn]
  change Aux.Q (X true t) (X false t)*C i-Aux.K (X true t) (X false t) = _
  cases i <;> simp only [Aux.Q,Aux.K,C,d,Bool.false_eq_true,if_false,if_true,
    Dyadic.ChordForm.delta] <;> ring

theorem z0_range (ht : t ∈ strip j) (i : Bool) : 99991/10^5 * Q t ≤ z0 i t ∧ z0 i t ≤ Q t := by
  have hc : 1 ≤ C i := by
    cases i
    · exact le_trans (by norm_num) Chart.p_bounds.1.le
    · exact le_trans (by norm_num) Chart.q_bounds.1.le
  obtain ⟨hk,hk'⟩ := strip_K ht
  unfold z0
  exact ⟨by linarith only [div_le_self hk hc,hk',(strip_Q ht).1],
    sub_le_self _ (div_nonneg hk (C_pos i).le)⟩

theorem ratio_range (ht : t ∈ strip j) (i : Bool) : 93/100 ≤ ratio i t ∧ ratio i t ≤ 1 := by
  have hq := strip_Qp ht
  have hz := z0_range ht i
  have hl := (le_div_iff₀ hq).mpr hz.1
  have hu := (div_le_one hq).mpr hz.2
  have hp : 0 < z0 i t / Q t := lt_of_lt_of_le (by norm_num) hl
  unfold ratio
  refine ⟨?_,Real.rpow_le_one hp.le hu (by linarith only [Chart.m_bounds.1])⟩
  have he : Chart.m-1 ≤ ((735:ℕ):ℝ) := by push_cast; linarith only [Chart.m_bounds.2]
  have hh := Real.rpow_le_rpow_of_exponent_ge hp hu he
  rw [Real.rpow_natCast] at hh
  have hk := one_add_mul_sub_le_pow (show -1 ≤ z0 i t/Q t by linarith only [hp]) 735
  push_cast at hk
  exact le_trans (by linarith only [hl]) (hk.trans hh)

private theorem scaled_P (ht : t ∈ strip j) (i : Bool) :
    P i (B i (X i t)) = (Q t)^(Chart.m-2:ℝ)*factor i t := by
  have hq := strip_Qp ht
  have hz : 0 < z0 i t := (mul_pos (by norm_num) hq).trans_le (z0_range ht i).1
  have he : (Q t)^(Chart.m-2:ℝ)*Q t*ratio i t = (z0 i t)^(Chart.m-1:ℝ) := by
    rw [← powers₁ hq,ratio,Real.div_rpow hz.le hq.le,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hq _).ne']
  rw [← z0_eq,P,← he,factor]
  ring

theorem E0_push (ht : t ∈ strip j) : HasDerivAt E0 ((Q t)^(Chart.m-2:ℝ)*push t) t := by
  apply (E0_der (strip_Qp ht)).congr_deriv
  rw [scaled_P ht true,scaled_P ht false,push]
  ring

private theorem mean_strip {u v : ℝ} (hu : u ∈ strip j) (hv : v ∈ strip j) (hw : u < v) :
    ∃ t ∈ strip j, (heightW v-heightW u)*push t = (E0 v-E0 u)*load t := by
  have hh : Icc u v ⊆ strip j := ordConnected_uIcc.out hu hv
  have hc : ContinuousOn E0 (Icc u v) := fun _ h => (E0_push (hh h)).continuousAt.continuousWithinAt
  have hd : ContinuousOn heightW (Icc u v) :=
    fun _ h => (heightW_der (strip_Qp (hh h))).continuousAt.continuousWithinAt
  obtain ⟨t,h,h'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope E0
    (fun t => (Q t)^(Chart.m-2:ℝ)*push t) hw hc
    (fun _ h => E0_push (hh (Ioo_subset_Icc_self h))) heightW
    (fun t => (Q t)^(Chart.m-2:ℝ)*load t) hd
    (fun _ h => heightW_der (strip_Qp (hh (Ioo_subset_Icc_self h))))
  have ht := hh (Ioo_subset_Icc_self h)
  refine ⟨t,ht,mul_left_cancel₀ (Real.rpow_pos_of_pos (strip_Qp ht) (Chart.m-2)).ne' ?_⟩
  linear_combination h'

theorem Window.shift_mean (hf : Window F) (j : Bool) :
    ∃ t ∈ strip j, shift j F * load t = push t := by
  have hu : epX j ∈ strip j := left_mem_uIcc
  have hv := hf.mem j
  have hu' : heightW (epX j) = 0 := by rw [heightW,show K _ = 0 from EllipseRef.epX_K j,mul_zero]
  have hv' := hf.good.weight j
  have hne : epX j ≠ x j F := by intro he; rw [he,hv'] at hu'; exact (weight_pos F).ne' hu'
  have hh : ∃ t ∈ strip j, weight F*push t = (E0 (x j F)-E0 (epX j))*load t := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨t,ht,h'⟩ := mean_strip hu hv h
      rw [hv',hu',sub_zero] at h'
      exact ⟨t,ht,h'⟩
    · obtain ⟨t,ht,h'⟩ := mean_strip hv hu h
      rw [hv',hu'] at h'
      exact ⟨t,ht,by linear_combination -h'⟩
  obtain ⟨t,ht,h⟩ := hh
  refine ⟨t,ht,?_⟩
  rw [shift,div_mul_eq_mul_div,div_eq_iff (weight_pos F).ne',mul_comm (push t)]
  exact h.symm

#print axioms Window.shift_mean
end
end LowChord
