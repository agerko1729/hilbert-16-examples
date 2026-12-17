import Quartic75.Deep.DPGeometry

/-!
# Wall primitive at a central level

The two boundary terms leave a density with denominator Q²K.
An arbitrary multiple of the derivative of the wall height can
be discarded. Choosing that multiple close to a residue removes
the large contribution near the left end of the ellipse.
-/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set MeasureTheory
open ChordForm (wallU wallW wallPsi primitive)

variable {l t a b : ℝ}

theorem T_der (t : ℝ) : HasDerivAt Aux.T (T' t) t := by
  have hi := hasDerivAt_id' t
  apply ((((hasDerivAt_const t (Data.t0:ℝ)).add (hi.const_mul (Data.t1:ℝ))).add
    ((hi.pow 3).const_mul (Data.t3:ℝ))).add ((hi.pow 5).const_mul (Data.t5:ℝ))).congr_deriv
  unfold T'
  ring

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

private theorem adjust_der (hq : 0 < Q t) (hk : 0 < K t) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne')
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,num,Pi.mul_apply]
  field_simp
  ring

theorem R_cont (hq : 0 < Q t) (hk : 0 < K t) : ContinuousAt R t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have h0 : Chart.m*Q t^2*K t ≠ 0 := by have := Chart.m_pos; positivity
  unfold R num T' Q' omega Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

theorem corrected_cont (c : ℝ) (hq : 0 < Q t) (hk : 0 < K t) : ContinuousAt (corrected c) t := by
  have hr := R_cont hq hk
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne'
  unfold corrected K' Q'
  fun_prop (disch := assumption)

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

theorem Good.wall_pos (ht : Good l) (hh : t ∈ uIcc (x false l) (x true l)) :
    0 < Q t ∧ 0 < K t := by
  rw [uIcc_of_le ht.contacts.ab.le] at hh
  exact ht.contacts.pos hh

theorem Good.R_int (ht : Good l) : IntervalIntegrable R volume (x false l) (x true l) :=
  ContinuousOn.intervalIntegrable fun _ hh =>
    (R_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt

theorem Good.corrected_eq (ht : Good l) (c : ℝ) :
    (∫ t in x false l..x true l, corrected c t) = ∫ t in x false l..x true l, R t := by
  have hb : IntervalIntegrable (corrected c) volume (x false l) (x true l) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (corrected_cont c (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have hd (t : ℝ) (hh : t ∈ uIcc (x false l) (x true l)) :
      HasDerivAt (fun t => c*Chart.m*Contact.height t) (R t-corrected c t) t := by
    obtain ⟨hq,hk⟩ := ht.wall_pos hh
    have h := ((Q_der t).log hq.ne').add (((K_der t).log hk.ne').div_const Chart.m)
    apply (h.const_mul (c*Chart.m)).congr_deriv
    unfold corrected
    field_simp [Chart.m_pos.ne']
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ht.R_int.sub hb)
  rw [intervalIntegral.integral_sub ht.R_int hb,ht.x_height,ht.x_height,sub_self] at hi
  linarith only [hi]

private theorem marker (ht : Good l) (i : Bool) :
    J (y i l)*B (x i l) = tau l *
    (primitive (wallU (x i l)) (wallW (x i l)) - (Data.g:ℝ)*Chart.m/Q (x i l) - adjust (x i l)) := by
  have hk := ht.k_end i
  have hp := ht.x_pos i
  change tau l/J (y i l) = _ at hk
  rw [div_eq_iff (J_pos _).ne'] at hk
  rw [hk,B,adjust]
  change _ = _ * (ChordForm.E (Q (x i l)) _ _ /(Q (x i l)*K (x i l)) - _ - _)
  field_simp [hp.1.ne',hp.2.ne',Chart.m_pos.ne']
  ring

theorem wall_eq (ht : Good l) :
    wall l = tau l*((∫ t in x false l..x true l, wallPsi t) +
      (primitive (wallU (x false l)) (wallW (x false l)) - (Data.g:ℝ)*Chart.m/Q (x false l)) -
      (primitive (wallU (x true l)) (wallW (x true l)) - (Data.g:ℝ)*Chart.m/Q (x true l))) := by
  have hp : IntervalIntegrable wallPsi volume (x false l) (x true l) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (psi_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have ha (t : ℝ) (hh : t ∈ uIcc (x false l) (x true l)) :=
    adjust_der (ht.wall_pos hh).1 (ht.wall_pos hh).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt ha (hp.sub ht.R_int)
  rw [intervalIntegral.integral_sub hp ht.R_int] at hi
  rw [wall,marker ht false,marker ht true]
  linear_combination -tau l*hi

#print axioms wall_eq
#print axioms Good.corrected_eq
end
end DeepChord
