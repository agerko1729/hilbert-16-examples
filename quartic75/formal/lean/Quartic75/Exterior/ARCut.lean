import Quartic75.Exterior.ARData
import Quartic75.Low.LOWallIntegral

/-! # The partial-fraction primitive on the exterior wall segments -/
namespace LowChord.Fractions
open Quartic75
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem gaps (hk : K t < 0) : t-epX false ≠ 0 ∧ epX true-t ≠ 0 := by
  rw [K_split] at hk
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk.ne).1).2,(mul_ne_zero_iff.mp hk.ne).2⟩

private theorem exterior_R (hq : 0 < Q t) (hk : K t < 0) :
    R t = (S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2 + sl/(t-epX false) - sr/(epX true-t) := by
  have h₁ : R t = N t / (K t*Q t^2) - (Data.g:ℝ)*Chart.m*Q' t/Q t^2 := by
    unfold R LateChord.num
    rw [N_eq]
    field_simp [Chart.m_pos.ne',hk.ne]
  obtain ⟨hl,hr⟩ := gaps hk
  rw [h₁,divided,affine,K_split]
  field_simp [Dyadic.Contact.a_pos.ne']
  ring

private theorem exlog_der (hq : 0 < Q t) :
    HasDerivAt (fun x => Real.log (root+x)-Real.log (root-x)) (2*root/Q t) t := by
  obtain ⟨hl,hr⟩ := root_dist hq
  have h := hasDerivAt_id' t
  apply (((h.const_add root).log hl.ne').sub ((h.const_sub root).log hr.ne')).congr_deriv
  field_simp
  rw [Qpoly,← root_sq]
  ring

private theorem exreg_der (hq : 0 < Q t) :
    HasDerivAt regular ((S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2) t := by
  have h := (hasDerivAt_const_mul l0 (x:=t)).add_const l1
  have h₂ := (hasDerivAt_const_mul y4 (x:=t)).add (h.div (qd t) hq.ne')
  have h₃ := h₂.add (((qd t).log hq.ne').const_mul l2)
  apply (h₃.add ((exlog_der hq).const_mul l3)).congr_deriv
  unfold S l0 l1 l2 l3 d0 d2
  field_simp [root_pos.ne',Z0p.ne']
  rw [Qpoly,Q']
  ring

theorem exterior_der (hq : 0 < Q t) (hk : K t < 0) : HasDerivAt primitive (R t) t := by
  obtain ⟨hl,hr⟩ := gaps hk
  have h := hasDerivAt_id' t
  have h₁ := ((h.sub_const (epX false)).log hl).const_mul sl
  have h₂ := ((h.const_sub (epX true)).log hr).const_mul sr
  apply (((exreg_der hq).add h₁).add h₂).congr_deriv
  rw [exterior_R hq hk]
  ring

end
end LowChord.Fractions

namespace RingChord
open Quartic75 Dyadic Set MeasureTheory
open ChordForm (wallU wallW wallPsi)
open LowChord (Q' K' R adjust)
open LateChord (Q_der K_der T_der omega)
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

private theorem adjust_der (hq : 0 < Q t) (hk : K t < 0) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne)
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,LateChord.num,Pi.mul_apply]
  field_simp [hk.ne]
  ring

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

def wallPot (t : ℝ) := cut t + adjust t

theorem wallPot_der (hq : 0 < Q t) (hk : K t < 0) : HasDerivAt wallPot (wallPsi t) t :=
  ((LowChord.Fractions.exterior_der hq hk).add (adjust_der hq hk)).congr_deriv (by ring)

theorem wallPot_integral (p : Peak75.Nominal.Curve) {a b : ℝ} (ho : a ≤ b)
    (he : ∀ s ∈ Icc a b, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s)) :
    (∫ s in a..b, -p.pull s) = wallPot (p.x a) - wallPot (p.x b) := by
  have hr (v : ℝ) (hv : v ∈ uIcc (p.x a) (p.x b)) : 0 < Q v ∧ K v < 0 := by
    obtain ⟨s,hs,rfl⟩ := intermediate_value_uIcc
      (fun s _ => (p.x_smooth s).continuousAt.continuousWithinAt) hv
    rw [uIcc_of_le ho] at hs
    have h := p.pos s
    rw [(he s hs).1,(he s hs).2] at h
    exact h
  have ht : IntervalIntegrable wallPsi volume (p.x a) (p.x b) :=
    ContinuousOn.intervalIntegrable (fun s hs => (psi_cont (hr s hs).1 (hr s hs).2).continuousWithinAt)
  rw [intervalIntegral.integral_neg,p.wall ho he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => wallPot_der (hr s hs).1 (hr s hs).2) ht]
  ring

end
end RingChord

