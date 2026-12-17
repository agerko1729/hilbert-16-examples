import Quartic77.Macro.TurnEdge

/-!
# The displacement of the near contact

Integrate along the short leg starting at the ellipse. Its length
cancels the small factor K at the moving end of the integral.
-/
namespace Low77.Turn
open Quartic77.Fixed Set MeasureTheory
noncomputable section
variable {F t : ℝ}
local notation "m" => Chart.m
local notation "aK" => Quartic77.Fixed.Dyadic.Contact.a

def axis (i : Bool) (t : ℝ) := ∫ s in 0..X i t, P i (B i s)

theorem High.end_shift (h : High F) :
    |shift true F - core (x true F)/(Qj F true*Kj F true)| ≤ 1/10^44 := by
  have he (i : Bool) : |(axis i (epX true)-axis i (x true F))/weight F| ≤ 1/10^45 := by
    have hc : Continuous (fun s => P i (B i s)) := (P_cont i).comp (B_cont i)
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) 0 (Xj F i true))
      (hc.intervalIntegrable (Xj F i true) (ep i))
    change axis i (x true F) + _ = axis i (epX true) at hi
    rw [←hi,add_sub_cancel_left]
    exact h.edge_int i
  have hl := EllipseRef77.epX_Q_pos true
  have hh := h.pow_small (v:=Q (epX true)) hl.le (by linarith only [ep_small,h.ql])
  have hd : |(Q (epX true))^(m-1:ℝ) * core (epX true) /weight F| ≤ 1/10^47 := by
    rw [EllipseRef77.power_pred,mul_div_right_comm,abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hl.le _) (weight_pos F).le)]
    exact (mul_le_mul hh ep_core (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hg : (Q (x true F))^(m-1:ℝ)*core (x true F)/weight F =
      core (x true F)/(Qj F true*Kj F true) := by
    change (Qj F true)^(m-1:ℝ)*core _ / weight F = _
    rw [EllipseRef77.power_pred,mul_div_right_comm,normpow h.span.good true,
      div_self (show 0 < Qj F true from (h.span.good.pos true).1).ne',one_pow]
    ring
  have hv := abs_le.mp hd
  have hu := abs_le.mp (he true)
  have hw := abs_le.mp (he false)
  rw [←hg,abs_le,shift]
  have hb (t : ℝ) : E0 t = (Q t)^(m-1:ℝ)*core t + (axis true t - axis false t) := rfl
  rw [hb,hb]
  simp only [add_div,sub_div] at hu hw ⊢
  constructor <;> linarith only [hv.1,hv.2,hu.1,hu.2,hw.1,hw.2]

theorem High.ref_small (h : High F) : |ref F| ≤ 1/10^44 := by
  have hu : -10 ≤ F-5 := by linarith only [h.floor]
  have hr := Low77.ref_small hu
  have ht : 10^44 ≤ Real.exp (2789*5) := by
    have he : (10:ℝ) ≤ Real.exp 5 := by linarith only [exp_five]
    have hp := pow_le_pow_left₀ (by norm_num) he 44
    rw [←Real.exp_nat_mul] at hp
    exact hp.trans (Real.exp_le_exp.mpr (by norm_num))
  have hq : -ref F * Real.exp (2789*5) = -ref (F-5) := by
    rw [log_reference,log_reference,←Real.exp_add]
    congr 1
    ring
  rw [abs_of_neg (ref_neg F),le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr (ref_neg F).le)).trans (by linarith only [hr,hq])

def length (F : ℝ) := x false F - epX false
def path (F s : ℝ) := epX false + length F*s
def den (F : ℝ) := aK*(epX true-x false F)
def scaled (F t : ℝ) :=
  let q := Qj F false
  let term := fun i => (z0 i t/q)^2788*num i (z0 i t)
  ((Q t/q)^2787 * ((m-1)*Q' t*core t + Q t*core' t) +
    q*(term true*(Data.c:ℝ) - term false*(Data.e:ℝ)))/(den F*q^2)
def leg (F s : ℝ) := scaled F (path F s)

theorem power_m2 (s : ℝ) : s^(m-2:ℝ) = s^(2787:ℕ) := by
  rw [Chart.m_eq,show (2789:ℝ)-2 = (2787:ℕ) by norm_num,Real.rpow_natCast]

theorem den_pos (h : Good F) : 0 < den F :=
  mul_pos Quartic77.Fixed.Dyadic.Contact.a_pos
    (sub_pos.mpr (interior_of_positive (h.pos false).2).2)

theorem weight_leg (h : Good F) :
    weight F = length F*den F*((Qj F false)^2787*(Qj F false)^2) := by
  rw [← h.weight_at false,K_split,EllipseRef77.power_m,show 2789=2787+2 from rfl,pow_add]
  unfold length den Qj
  ring

theorem path_pos (h : Good F) {s : ℝ} (hs : s ∈ uIcc (0:ℝ) 1) : 0 < Q (path F s) := by
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨hl,hr⟩ := interior_of_positive (h.pos false).2
  have hp : 0 ≤ length F := sub_nonneg.mpr hl.le
  have he : path F s ∈ Icc (epX false) (epX true) := by
    unfold path
    have hh : length F ≤ epX true - epX false := sub_le_sub_right hr.le _
    constructor <;> linarith only [hh,mul_nonneg hp hs.1,mul_le_mul_of_nonneg_left hs.2 hp]
  exact lt_of_lt_of_le (by norm_num) (Low77.q_range he).1

theorem scaled_eq (h : Good F) (ht : 0 < Q t) :
    scaled F t = (deriv E0 t)*length F/weight F := by
  rw [scaled,(E0_der ht).deriv,P_eq,P_eq,←z0_eq,←z0_eq,power_m2,weight_leg h]
  have hq : 0 < Qj F false := (h.pos false).1
  have hd := den_pos h
  have hl : 0 < length F := sub_pos.mpr (interior_of_positive (h.pos false).2).1
  simp only [div_pow]
  rw [show (Qj F false)^2788 = (Qj F false)^2787*Qj F false from pow_succ _ _]
  have hv := pow_pos hq 2787
  generalize (Qj F false)^2787 = w at hv ⊢
  field_simp
  ring

theorem leg_cont (F : ℝ) : Continuous (leg F) := by
  have he : Continuous Q := continuous_iff_continuousAt.mpr (fun t => (Late77.Q_der t).continuousAt)
  have hk : Continuous K := continuous_iff_continuousAt.mpr (fun t => (Late77.K_der t).continuousAt)
  have hb : Continuous core := continuous_iff_continuousAt.mpr (fun t => (core_der t).continuousAt)
  unfold leg path scaled num z0 core' Late77.Q' Late77.T'
    Quartic77.Fixed.Dyadic.ChordForm.wallU Quartic77.Fixed.Dyadic.ChordForm.wallW Aux.W Aux.U
  fun_prop

theorem begin_shift (h : Good F) : shift false F = ∫ s in (0:ℝ)..1, leg F s := by
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => E0 (path F r)/weight F) (leg F s) s := by
    have hp : HasDerivAt (path F) (length F) s := by
      apply (((hasDerivAt_id' s).const_mul (length F)).const_add _).congr_deriv
      rw [mul_one]
    rw [leg,scaled_eq h (path_pos h hs)]
    exact (((E0_der (path_pos h hs)).differentiableAt.hasDerivAt.comp s hp).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((leg_cont F).intervalIntegrable _ _),
    shift,sub_div]
  simp only [path,length,mul_one,mul_zero,add_zero,add_sub_cancel]

end
end Low77.Turn
