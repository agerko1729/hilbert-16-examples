import Quartic75.Low.LOWallFrac
import Quartic75.Low.LOCut

/-!
# Exact primitive of the cut density

Logarithms of small distances to the ellipse are eliminated by the
height identity, before any numerical bounds are applied.
-/
namespace LowChord.Fractions
open Quartic75
noncomputable section
set_option autoImplicit false
variable {t F : ℝ}

theorem root_dist (hq : 0 < Q t) : 0 < root+t ∧ 0 < root-t := by
  rw [Qpoly,← root_sq] at hq
  constructor <;> nlinarith only [hq,root_pos]

private theorem log_der (hq : 0 < Q t) :
    HasDerivAt (fun x => Real.log (root+x)-Real.log (root-x)) (2*root/Q t) t := by
  obtain ⟨hl,hr⟩ := root_dist hq
  have h := hasDerivAt_id' t
  apply (((h.const_add root).log hl.ne').sub ((h.const_sub root).log hr.ne')).congr_deriv
  field_simp
  rw [Qpoly,← root_sq]
  ring

private theorem reg_der (hq : 0 < Q t) :
    HasDerivAt regular ((S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2) t := by
  have h := (hasDerivAt_const_mul l0 (x:=t)).add_const l1
  have h₂ := (hasDerivAt_const_mul y4 (x:=t)).add (h.div (qd t) hq.ne')
  have h₃ := h₂.add (((qd t).log hq.ne').const_mul l2)
  apply (h₃.add ((log_der hq).const_mul l3)).congr_deriv
  unfold S l0 l1 l2 l3 d0 d2
  field_simp [root_pos.ne',Z0p.ne']
  rw [Qpoly,Q']
  ring

theorem primitive_der (hq : 0 < Q t) (hk : 0 < K t) : HasDerivAt primitive (R t) t := by
  obtain ⟨hl,hr⟩ := distances hk
  have h := hasDerivAt_id' t
  have h₁ := ((h.sub_const (epX false)).log hl.ne').const_mul sl
  have h₂ := ((h.const_sub (epX true)).log hr.ne').const_mul sr
  apply (((reg_der hq).add h₁).add h₂).congr_deriv
  rw [R_split hq hk]
  ring

theorem integral (hf : Good F) : diff cut F = diff primitive F := by
  rw [← hf.cut_diff]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => primitive_der (hf.wall_pos h).1 (hf.wall_pos h).2) hf.R_int

def cross (F : ℝ) := Dyadic.Contact.a*(x true F-epX false)*(epX true-x false F)
def offset (F : ℝ) := diff regular F - (sr-sl)*Real.log (cross F) -
  Chart.m*(sr*Real.log (Q (x true F))-sl*Real.log (Q (x false F)))
def alpha := Chart.m*(sr-sl)

private theorem logs (hf : Good F) (j : Bool) :
    Chart.m*(F-Real.log (Q (x j F))) = Real.log Dyadic.Contact.a +
      Real.log (x j F-epX false) + Real.log (epX true-x j F) := by
  obtain ⟨hl,hr⟩ := distances (hf.pos j).2
  have he : Real.log (Q (x j F))+Real.log (K (x j F))/Chart.m = F := hf.height j
  rw [K_split,Real.log_mul (mul_ne_zero Dyadic.Contact.a_pos.ne' hl.ne') hr.ne',
    Real.log_mul Dyadic.Contact.a_pos.ne' hl.ne'] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

theorem cut_eq (hf : Good F) : diff cut F = alpha*F + offset F := by
  obtain ⟨hl,_⟩ := distances (hf.pos true).2
  obtain ⟨_,hr⟩ := distances (hf.pos false).2
  rw [integral hf]
  unfold alpha offset diff primitive cross
  rw [Real.log_mul (mul_ne_zero Dyadic.Contact.a_pos.ne' hl.ne') hr.ne',
    Real.log_mul Dyadic.Contact.a_pos.ne' hl.ne']
  linear_combination sl*(logs hf false)-sr*(logs hf true)

#print axioms cut_eq
end
end LowChord.Fractions
