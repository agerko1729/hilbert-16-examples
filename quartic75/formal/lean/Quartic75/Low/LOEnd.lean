import Quartic75.Low.LOEndBand
import Quartic75.Low.LOPower
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Every height of the four low tests has both contacts in the thin strips -/
namespace LowChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

def load (t : ℝ) := Q t^2*K' t + Chart.m*Q' t*Q t*K t

theorem heightW_der (hq : 0 < Q t) :
    HasDerivAt heightW ((Q t)^(Chart.m-2:ℝ)*load t) t := by
  apply (((qd t).rpow_const (p:=Chart.m) (Or.inl hq.ne')).mul (kd t)).congr_deriv
  rw [powers₁ hq,powers₂ hq,load]
  ring

theorem heightW_eq (hq : 0 < Q t) (hk : 0 < K t) :
    heightW t = weight (Dyadic.Contact.height t) := by
  change Q t ^ Chart.m * K t = Real.exp (Chart.m*(Real.log (Q t)+Real.log (K t)/Chart.m))
  rw [Real.rpow_def_of_pos hq,mul_add,mul_div_cancel₀ _ Chart.m_pos.ne',
    Real.exp_add,Real.exp_log hk,mul_comm (Real.log _)]

theorem Good.weight (hf : Good F) (j : Bool) : heightW (x j F) = LowChord.weight F := by
  rw [heightW_eq (hf.pos j).1 (hf.pos j).2,hf.height j]

private theorem Window.root (hf : Window F) (j : Bool) :
    ∃ t ∈ strip j, 0 < Q t ∧ 0 < K t ∧ Dyadic.Contact.height t = F := by
  have hc : ContinuousOn heightW (strip j) :=
    fun _ ht => (heightW_der (strip_Qp ht)).continuousAt.continuousWithinAt
  have hz : heightW (epX j) = 0 := by rw [heightW,show K _ = 0 from EllipseRef.epX_K j,mul_zero]
  have hs : weight F ∈ uIcc (heightW (epX j)) (heightW (tip j)) := by
    rw [hz,uIcc_of_le ((weight_pos F).le.trans (hf.tip_bound j))]
    exact ⟨(weight_pos _).le,hf.tip_bound j⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc hc hs
  have hq := strip_Qp ht
  have hw : 0 < heightW t := by rw [he]; exact weight_pos F
  have hk : 0 < K t := pos_of_mul_pos_right hw
    (Real.rpow_pos_of_pos hq Chart.m).le
  rw [heightW_eq hq hk] at he
  exact ⟨t,ht,hq,hk,mul_left_cancel₀ Chart.m_pos.ne' (Real.exp_injective he)⟩

theorem Window.f_range (hf : Window F) : -51 < F ∧ F ≤ -8/10 := by
  have he : (27/10:ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hl : (27/10:ℝ)^51 ≤ Real.exp 51 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num) he 51
    rw [← Real.exp_nat_mul] at h
    simpa only [Nat.cast_ofNat,mul_one] using h
  have hh : Real.exp (-51:ℝ) < 154/10^24 := by
    rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
    linarith only [hl]
  exact ⟨Real.exp_lt_exp.mp (hh.trans_le hf.1),by linarith only [Real.add_one_le_exp F,hf.2]⟩

theorem Window.h_range (hf : Window F) : 1/2 < Chart.T-F ∧ Chart.T-F < 51 := by
  have hq : -1/5 ≤ Real.log (Q 0) :=
    (le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<933/1000 by norm_num))).trans
      (Real.log_le_log (by norm_num) Chart.wall_at_zero.1.le)
  have hk : -10 ≤ Real.log (K 0) :=
    (le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/10 by norm_num))).trans
      (Real.log_le_log (by norm_num) Chart.wall_at_zero.2.le)
  have hk' : -1/20 ≤ Real.log (K 0)/Chart.m :=
    (le_div_iff₀ Chart.m_pos).mpr (by linarith only [hk,Chart.m_bounds.1])
  have ht : Real.log (Q 0)+Real.log (K 0)/Chart.m ≤ Chart.T := Chart.T_lower
  have hu : Chart.T ≤ 0 := by
    rw [← Dyadic.Contact.xi_height]
    refine add_nonpos (Real.log_nonpos Dyadic.Contact.xi_Q.le ?_)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos Dyadic.Contact.xi_K.le (Chart.K_upper _ _)) Chart.m_pos.le)
    change Q _ ≤ 1
    rw [Q_eq]
    linarith only [sq_nonneg (Data.d:ℝ),sq_nonneg Dyadic.Contact.xi]
  constructor <;> linarith only [hq,hk',ht,hu,hf.f_range.1,hf.f_range.2]

private theorem Window.ends (hf : Window F) : Good F ∧ ∀ j, x j F ∈ strip j := by
  obtain ⟨u,hu,hqu,hku,hl⟩ := hf.root false
  obtain ⟨v,hv,hqv,hkv,hr⟩ := hf.root true
  have h₁ : u < 0 := by linarith only [(strip_left hu).2]
  have h₂ : 54/100 < v := by linarith only [(strip_right hv).1]
  have h : Center75.Nominal.Contacts (Chart.T-F) u v :=
    ⟨by linarith only [h₁,Dyadic.ChordForm.xi_range.1],by linarith only [h₂,Dyadic.ChordForm.xi_range.2],
      ⟨hqu,hku⟩,⟨hqv,hkv⟩,by linarith only [hl],by linarith only [hr]⟩
  have he : x false F = u := congrArg Prod.fst h.endpoints
  have he' : x true F = v := congrArg Prod.snd h.endpoints
  refine ⟨⟨by rwa [he,he'],by rwa [he],by rwa [he'],
    ⟨lt_trans (by norm_num) hf.h_range.1,hf.h_range.2⟩⟩,?_⟩
  intro j
  cases j
  · rwa [he]
  · rwa [he']

theorem Window.good (hf : Window F) : Good F := hf.ends.1
theorem Window.mem (hf : Window F) (j : Bool) : x j F ∈ strip j := hf.ends.2 j
theorem Window.displacement (hf : Window F) (j : Bool) : |x j F-epX j| ≤ 35/10^7 :=
  (strip_split (hf.mem j)).2.2.2

theorem window_w (hf : Window F) :
    -282453/10^6 ≤ X false (x false F) ∧ X false (x false F) ≤ -282450/10^6 ∧
      89995/10^6 ≤ X false (x true F) ∧ X false (x true F) ≤ 89997/10^6 := by
  have h := (Bounds.XF false (Bounds.stripF (hf.mem false))).range (-282453) (-282450) (10^6)
    (by decide +kernel)
  have k := (Bounds.XF false (Bounds.stripF (hf.mem true))).range 89995 89997 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

#print axioms Window.good
#print axioms window_w
end
end LowChord
