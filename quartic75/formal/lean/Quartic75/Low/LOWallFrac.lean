import Quartic75.Low.LOWallCoeff

/-! # Removal of the two ellipse poles from the cut density -/
namespace LowChord.Fractions
open Quartic75
noncomputable section
set_option autoImplicit false

private def rem0 := n0-K 0*y0-cl*Z0^2
private def rem1 := n1-K 0*y1-2*Dyadic.Contact.b*y0-cr*Z0^2

private theorem rem_eq (t : ℝ) :
    N t - K t*S t - (cl+cr*t)*Q t^2 = rem0+t*rem1 := by
  have hn := Dyadic.Contact.a_pos.ne'
  have h4 := (eq_div_iff hn).mp (show y4 = -n6/Dyadic.Contact.a from rfl)
  have h3 := (eq_div_iff hn).mp (show y3 = (2*Dyadic.Contact.b*y4+cr-n5)/Dyadic.Contact.a from rfl)
  have h2 := (eq_div_iff hn).mp (show y2 = (2*Dyadic.Contact.b*y3+K 0*y4+cl-n4)/Dyadic.Contact.a from rfl)
  have h1 := (eq_div_iff hn).mp (show y1 = (2*Dyadic.Contact.b*y2+K 0*y3-2*Z0*cr-n3)/Dyadic.Contact.a from rfl)
  have h0 := (eq_div_iff hn).mp (show y0 = (2*Dyadic.Contact.b*y1+K 0*y2-2*Z0*cl-n2)/Dyadic.Contact.a from rfl)
  rw [N,S,Qpoly,K_eq t,rem0,rem1]
  linear_combination t^6*h4 + t^5*h3 + t^4*h2 + t^3*h1 + t^2*h0

theorem affine (t : ℝ) : cl+cr*t =
    Dyadic.Contact.a*(sl*(epX true-t)-sr*(t-epX false)) := by
  unfold cl cr
  ring

private theorem pole (j : Bool) : rem0+epX j*rem1 = 0 := by
  rw [← rem_eq,show K (epX j)=0 from EllipseRef.epX_K j,zero_mul,sub_zero,affine]
  have ha := Dyadic.Contact.a_pos.ne'
  have he := (sub_pos.mpr ep_order).ne'
  have hq : Q (epX j) ≠ 0 := (EllipseRef.epX_Q_pos j).ne'
  cases j
  · rw [sub_self,mul_zero,sub_zero,sl]
    field_simp
    ring
  · rw [sub_self,mul_zero,zero_sub,sr]
    field_simp
    ring

theorem divided (t : ℝ) : N t = K t*S t + (cl+cr*t)*Q t^2 := by
  have hh : (epX true-epX false)*rem1 = 0 := by
    linear_combination pole true - pole false
  have h₁ := (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr ep_order).ne'
  have h₀ := pole false
  rw [h₁,mul_zero,add_zero] at h₀
  have h := rem_eq t
  rw [h₀,h₁,mul_zero,add_zero] at h
  linarith only [h]

variable {t : ℝ}

theorem distances (hk : 0 < K t) : 0 < t-epX false ∧ 0 < epX true-t := by
  rw [K_split,mul_assoc] at hk
  rcases mul_pos_iff.mp (pos_of_mul_pos_right hk Dyadic.Contact.a_pos.le) with h|h
  · exact h
  · linarith only [h.1,h.2,ep_order]

theorem R_split (hq : 0 < Q t) (hk : 0 < K t) :
    R t = (S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2 + sl/(t-epX false) - sr/(epX true-t) := by
  have h₁ : R t = N t / (K t*Q t^2) - (Data.g:ℝ)*Chart.m*Q' t/Q t^2 := by
    unfold R LateChord.num
    rw [N_eq]
    field_simp [Chart.m_pos.ne']
  obtain ⟨hl,hr⟩ := distances hk
  rw [h₁,divided,affine,K_split]
  field_simp [Dyadic.Contact.a_pos.ne']
  ring

end
end LowChord.Fractions
