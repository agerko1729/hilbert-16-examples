import Quartic75.Low.LOContact
import Quartic75.Late.LLWallEq

/-! # The low wall integral as a difference of primitives -/

namespace LowChord
open Quartic75 Dyadic Set MeasureTheory
open ChordForm (wallU wallW wallPsi primitive)
open LateChord (Q_der K_der T_der R_cont omega)
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

def adjust (t : ℝ) :=
  Aux.T t/(Chart.m*Q t*K t) - (Data.g:ℝ)*Chart.m/Q t

private theorem adjust_der (hq : 0 < Q t) (hk : 0 < K t) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne')
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,LateChord.num,Pi.mul_apply]
  field_simp
  ring

private theorem psi_cont (hq : 0 < Q t) (hk : 0 < K t) : ContinuousAt wallPsi t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne'
  have hd := mul_ne_zero hq' hk'
  rw [show wallPsi = fun t =>
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) from funext psi_eq]
  unfold omega K' Q' Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

theorem Good.wall_pos (ht : Good F) (hh : t ∈ uIcc (x false F) (x true F)) :
    0 < Q t ∧ 0 < K t := by
  rw [uIcc_of_le ht.contacts.ab.le] at hh
  exact ht.contacts.pos hh

theorem Good.R_int (ht : Good F) : IntervalIntegrable R volume (x false F) (x true F) :=
  ContinuousOn.intervalIntegrable fun _ hh =>
    (R_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt

private theorem R_measurable : StronglyMeasurable R := by
  have hQ : Continuous Q := continuous_iff_continuousAt.mpr (fun t => (Q_der t).continuousAt)
  have hK : Continuous K := continuous_iff_continuousAt.mpr (fun t => (K_der t).continuousAt)
  have hn : Continuous LateChord.num := by
    unfold LateChord.num T' Q' omega Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
      wallU wallW Aux.U Aux.W Aux.Q
    fun_prop
  exact (hn.measurable.div ((measurable_const.mul (hQ.measurable.pow_const 2)).mul
    hK.measurable)).stronglyMeasurable

theorem Good.cut_int (hf : Good F) (j : Bool) : IntervalIntegrable R volume 0 (x j F) := by
  apply hf.R_int.mono_set
  unfold uIcc
  cases j
  · have hr : 0 < x true F := by linarith only [hf.right]
    simp only [min_eq_right hf.left.le,max_eq_left hf.left.le,
      min_eq_left hf.contacts.ab.le,max_eq_right hf.contacts.ab.le]
    exact Icc_subset_Icc le_rfl hr.le
  · have hr : 0 < x true F := by linarith only [hf.right]
    simp only [min_eq_left hr.le,max_eq_right hr.le,
      min_eq_left hf.contacts.ab.le,max_eq_right hf.contacts.ab.le]
    exact Icc_subset_Icc hf.left.le le_rfl

theorem Good.cut_der (hf : Good F) (j : Bool) : HasDerivAt cut (R (x j F)) (x j F) :=
  intervalIntegral.integral_hasDerivAt_right (hf.cut_int j)
    R_measurable.stronglyMeasurableAtFilter (R_cont (hf.pos j).1 (hf.pos j).2)

theorem Good.cut_diff (hf : Good F) : (∫ t in x false F..x true F, R t) = diff cut F := by
  have he := intervalIntegral.integral_add_adjacent_intervals (hf.cut_int false) hf.R_int
  unfold diff cut
  linarith only [he]

theorem Good.wall_eq (hf : Good F) :
    (∫ t in x false F..x true F, wallPsi t) = diff cut F + diff adjust F := by
  have hp : IntervalIntegrable wallPsi volume (x false F) (x true F) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (psi_cont (hf.wall_pos hh).1 (hf.wall_pos hh).2).continuousWithinAt
  have hd (t : ℝ) (hh : t ∈ uIcc (x false F) (x true F)) :=
    adjust_der (hf.wall_pos hh).1 (hf.wall_pos hh).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.sub hf.R_int)
  rw [intervalIntegral.integral_sub hp hf.R_int,hf.cut_diff] at hi
  change _ = _ + (adjust (x true F)-adjust (x false F))
  linarith only [hi]

end
end LowChord

