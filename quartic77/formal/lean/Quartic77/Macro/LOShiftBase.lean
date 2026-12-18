import Quartic77.Macro.Location
import Quartic77.Macro.LOBase

/-! # Cauchy's mean value theorem cancels a high power at the contacts -/

namespace Low77
open Quartic77.Fixed Set
noncomputable section
variable {F t : ℝ} {j : Bool}

def tip (j : Bool) := if j then epX true - 1/10^16 else epX false + 1/10^16
def strip (j : Bool) := uIcc (epX j) (tip j)

theorem strip_l : strip false = Icc (epX false) (epX false+1/10^16) := by
  exact uIcc_of_le (by unfold tip; norm_num)

theorem strip_r : strip true = Icc (epX true-1/10^16) (epX true) := by
  exact uIcc_of_ge (by unfold tip; norm_num)

theorem strip_region (ht : t ∈ strip j) :
    t ∈ Icc (epX false) (epX true) ∧ |t-epX j| ≤ 1/10^16 := by
  have h₁ := ep_left.2
  have h₂ := ep_right.1
  cases j <;> simp only [strip_l,strip_r,mem_Icc,abs_le] at ht ⊢
  all_goals repeat' constructor
  all_goals linarith only [ht.1,ht.2,h₁,h₂]

theorem strip_loc (h : t ∈ strip j) : |t-epX j| ≤ 1/10^12 :=
  (strip_region h).2.trans (by norm_num)

theorem Low.mem (hf : Low F) (j : Bool) : x j F ∈ strip j := by
  have h := abs_le.mp (hf.loc j)
  have hw := interior_of_positive (hf.good.pos j).2
  cases j <;> simp only [strip_l,strip_r,mem_Icc] <;>
    constructor <;> linarith only [h.1,h.2,hw.1,hw.2]

theorem strip_Q (h : t ∈ strip j) : 4929/10^5 ≤ Q t ∧ Q t ≤ 1 :=
  q_range (strip_region h).1

theorem strip_Qp (h : t ∈ strip j) : 0 < Q t := lt_of_lt_of_le (by norm_num) (strip_Q h).1

theorem strip_K (h : t ∈ strip j) : 0 ≤ K t ∧ K t ≤ 1/10^14 := by
  obtain ⟨⟨hl,hr⟩,hd⟩ := strip_region h
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hr
  have h₃ : t-epX false ≤ 2 := by linarith only [hr,ep_right.2,ep_left.1]
  have h₄ : epX true-t ≤ 2 := by linarith only [hl,ep_right.2,ep_left.1]
  have ha : Quartic77.Fixed.Dyadic.Contact.a ≤ 3 := by linarith only [a_range.2]
  have hb := Quartic77.Fixed.Dyadic.Contact.a_pos
  rw [K_split]
  refine ⟨by positivity,?_⟩
  cases j
  · have hw := (abs_le.mp hd).2
    exact (mul_le_mul (mul_le_mul ha hw h₁ (by norm_num)) h₄ h₂ (by positivity)).trans (by norm_num)
  · have hw : epX true-t ≤ 1/10^16 := by linarith only [(abs_le.mp hd).1]
    exact (mul_le_mul (mul_le_mul ha h₃ h₁ (by norm_num)) hw h₂ (by positivity)).trans (by norm_num)

def heightW (t : ℝ) := Q t ^ Chart.m * K t

def load (t : ℝ) := Q t^2*K' t + Chart.m*Q' t*Q t*K t

theorem heightW_der (hq : 0 < Q t) :
    HasDerivAt heightW ((Q t)^(Chart.m-2:ℝ)*load t) t := by
  apply (((qd t).rpow_const (p:=Chart.m) (Or.inl hq.ne')).mul (kd t)).congr_deriv
  rw [powers₁ hq,powers₂ hq,load]
  ring

theorem heightW_eq (hq : 0 < Q t) (hk : 0 < K t) :
    heightW t = weight (Quartic77.Fixed.Dyadic.Contact.height t) := by
  change Q t ^ Chart.m * K t = Real.exp (Chart.m*(Real.log (Q t)+Real.log (K t)/Chart.m))
  rw [Real.rpow_def_of_pos hq,mul_add,mul_div_cancel₀ _ Chart.m_pos.ne',
    Real.exp_add,Real.exp_log hk,mul_comm (Real.log _)]

theorem Good.weight (hf : Good F) (j : Bool) : heightW (x j F) = Low77.weight F := by
  rw [heightW_eq (hf.pos j).1 (hf.pos j).2,hf.height j]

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
    Quartic77.Fixed.Dyadic.ChordForm.delta] <;> ring

theorem z0_range (ht : t ∈ strip j) (i : Bool) : (1-1/10^10) * Q t ≤ z0 i t ∧ z0 i t ≤ Q t := by
  have hc : 1 ≤ C i := by
    cases i
    · exact le_trans (by norm_num) Chart.p_bounds.1.le
    · exact le_trans (by norm_num) Chart.q_bounds.1.le
  obtain ⟨hk,hk'⟩ := strip_K ht
  unfold z0
  exact ⟨by linarith only [div_le_self hk hc,hk',(strip_Q ht).1],
    sub_le_self _ (div_nonneg hk (C_pos i).le)⟩

theorem ratio_range (ht : t ∈ strip j) (i : Bool) : 999/1000 ≤ ratio i t ∧ ratio i t ≤ 1 := by
  have hq := strip_Qp ht
  have hz := z0_range ht i
  have hl := (le_div_iff₀ hq).mpr hz.1
  have hu := (div_le_one hq).mpr hz.2
  have hp : 0 < z0 i t / Q t := lt_of_lt_of_le (by norm_num) hl
  unfold ratio
  refine ⟨?_,Real.rpow_le_one hp.le hu (by linarith only [Chart.m_bounds.1])⟩
  have he : Chart.m-1 ≤ ((2789:ℕ):ℝ) := by push_cast; linarith only [Chart.m_bounds.2]
  have hh := Real.rpow_le_rpow_of_exponent_ge hp hu he
  rw [Real.rpow_natCast] at hh
  have hk := one_add_mul_sub_le_pow (show -1 ≤ z0 i t/Q t by linarith only [hp]) 2789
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

theorem Low.shift_mean (hf : Low F) (j : Bool) :
    ∃ t ∈ strip j, shift j F * load t = push t := by
  have hu : epX j ∈ strip j := left_mem_uIcc
  have hv := hf.mem j
  have hu' : heightW (epX j) = 0 := by rw [heightW,show K _ = 0 from EllipseRef77.epX_K j,mul_zero]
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

end
end Low77
