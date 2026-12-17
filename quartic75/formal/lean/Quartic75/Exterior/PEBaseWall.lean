import Quartic75.Exterior.PEMassBase
import Quartic75.Exterior.PKWallEq

/-! # The common wall primitive and the normalized endpoint terms -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

open Dyadic MeasureTheory
open ChordForm (wallPsi primitive)
open LateChord (T_der K_der Q_der T' num omega corrected)
variable {F t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

private def adjust (t : ℝ) :=
  Aux.T t/(Chart.m*Q t*K t) - (Data.g:ℝ)*Chart.m/Q t

private theorem adjust_der (hq : 0 < Q t) (hk : K t < 0) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne)
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,LateChord.num,Pi.mul_apply]
  field_simp [show LateChord.K t ≠ 0 from hk.ne,hk.ne]
  ring

open PKChord (R_cont corrected_cont)

private theorem psi_cont (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt wallPsi t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne
  have hd := mul_ne_zero hq' hk'
  rw [show wallPsi = fun t =>
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) from funext psi_eq]
  unfold omega K' Q' Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)


theorem Good.wall_pos (ht : Good F) (hh : t ∈ uIcc (l F) (r F)) : 0 < Q t ∧ K t < 0 := by
  rw [uIcc_of_le ht.contacts.order.le] at hh
  constructor
  · rw [LowChord.Q_eq]
    change 0 < 1-d^2-t^2
    nlinarith only [ht.left.1,hh.1,hh.2,ht.contacts.neg,Peak75.d_bounds.1,Peak75.d_bounds.2]
  · rw [←neg_pos,Locate.Kfact]
    have h₁ := sub_pos.mpr (hh.2.trans_lt ht.right.2)
    have h₂ := sub_pos.mpr ((hh.2.trans_lt ht.right.2).trans LowChord.ep_order)
    have hp := Contact.a_pos
    positivity

theorem Good.R_int (ht : Good F) : IntervalIntegrable R volume (l F) (r F) :=
  ContinuousOn.intervalIntegrable fun _ hh =>
    (R_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt

theorem Good.corrected_eq (ht : Good F) (c : ℝ) :
    (∫ t in l F..r F, corrected c t) = ∫ t in l F..r F, R t := by
  have hb : IntervalIntegrable (corrected c) volume (l F) (r F) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (corrected_cont c (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have hd (t : ℝ) (hh : t ∈ uIcc (l F) (r F)) :
      HasDerivAt (fun t => c*Chart.m*Contact.height t) (R t-corrected c t) t := by
    obtain ⟨hq,hk⟩ := ht.wall_pos hh
    have h := ((Q_der t).log hq.ne').add (((K_der t).log hk.ne).div_const Chart.m)
    apply (h.const_mul (c*Chart.m)).congr_deriv
    unfold corrected
    field_simp [Chart.m_pos.ne']
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ht.R_int.sub hb)
  rw [intervalIntegral.integral_sub ht.R_int hb,ht.contacts.hi,ht.contacts.lo,sub_self] at hi
  linarith only [hi]


private lemma marker (hq : 0 < Q t) (_hk : K t < 0) :
    Peak75.Nominal.wallBase t - adjust t = B t/K t := by
  have hm := Chart.m_pos
  unfold Peak75.Nominal.wallBase Peak75.Nominal.base adjust B
  change ChordForm.E (Q t) (wallU t) (wallW t)/(Q t*K t) - (Data.g:ℝ)*Chart.m/Q t - _ = _
  field_simp
  ring

theorem Good.wall_eq (ht : Good F) :
    (∫ t in l F..r F, wallPsi t) + Peak75.Nominal.wallBase (l F) - Peak75.Nominal.wallBase (r F) =
      wall F + eu (r F) / weight F := by
  have hp : IntervalIntegrable wallPsi volume (l F) (r F) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (psi_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have ha (t : ℝ) (hh : t ∈ uIcc (l F) (r F)) :=
    adjust_der (ht.wall_pos hh).1 (ht.wall_pos hh).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt ha (hp.sub ht.R_int)
  rw [intervalIntegral.integral_sub hp ht.R_int] at hi
  have hl := marker ht.contacts.left.1 ht.contacts.left.2
  have hr := marker ht.contacts.right.1 ht.contacts.right.2
  have hh : eu (r F)/weight F = - (B (r F)/K (r F)) := by
    rw [←weight_eq F ht.Y_pos,ht.kAt_Y,Y,eu]
    have hq : 0 < Q (r F) := ht.Y_pos
    have hk : K (r F) ≠ 0 := ht.contacts.right.2.ne
    field_simp
  rw [wall,hh]
  linarith only [hi,hl,hr]

end
end PeakEarly
