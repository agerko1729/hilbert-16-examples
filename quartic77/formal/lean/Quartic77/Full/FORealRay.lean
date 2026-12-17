import Quartic77.Full.FORealPanel
import Quartic77.Full.FODeriv

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal

theorem B1_eq (t : ℝ) : coeff.B1 t = rat.B₁ t := by
  simp only [Coeff.B1,Coeff.sq,coeff,rat,pow_two]
theorem B2_eq (t : ℝ) : coeff.B2 t = rat.B₂ t := by
  simp only [Coeff.B2,Coeff.sq,coeff,rat,pow_two]
theorem B1d_eq (t i : ℝ) : coeff.B1d t i = i*deriv rat.B₁ t := by
  rw [(rat_B₁ t).deriv]
  unfold Coeff.B1d coeff
  dsimp only
  ring
theorem B2d_eq (t i : ℝ) : coeff.B2d t i = i*deriv rat.B₂ t := by
  rw [(rat_B₂ t).deriv]
  unfold Coeff.B2d coeff
  dsimp only
  ring

theorem J_eq (t : ℝ) : coeff.J t = rat.J t := by
  simp only [Coeff.J,Coeff.sq,B1_eq,B2_eq,Rays.J,pow_two]
theorem L_eq (t : ℝ) : coeff.L t = rat.L t := by
  simp only [Coeff.L,Coeff.sq,B1_eq,B2_eq,Rays.L,pow_two]
  rfl

theorem Jd_eq (t i : ℝ) : coeff.Jd t i = i*deriv rat.J t := by
  have h : HasDerivAt rat.J _ t := ((rat_B₁ t).pow 2).add ((rat_B₂ t).pow 2)
  rw [Coeff.Jd,B1_eq,B2_eq,B1d_eq,B2d_eq,h.deriv,(rat_B₁ t).deriv,(rat_B₂ t).deriv]
  ring
theorem Ld_eq (t i : ℝ) : coeff.Ld t i = i*deriv rat.L t := by
  have h : HasDerivAt rat.L _ t :=
    (((rat_B₁ t).pow 2).const_mul p).add (((rat_B₂ t).pow 2).const_mul q)
  rw [Coeff.Ld,B1_eq,B2_eq,B1d_eq,B2d_eq,h.deriv,(rat_B₁ t).deriv,(rat_B₂ t).deriv,
    show coeff.p=p from rfl,show coeff.q=q from rfl]
  ring

theorem Q_eq (t v : ℝ) : coeff.Q t v = 1-rat.J t*v^2 := by
  rw [Coeff.Q,Coeff.sq,J_eq]; ring
theorem K_eq (t v : ℝ) : coeff.K t v = 1-rat.L t*v^2 := by
  rw [Coeff.K,Coeff.sq,L_eq]; ring
theorem den_eq (t v : ℝ) : coeff.den t v = Chart.m*rat.J t*coeff.K t v+rat.L t*coeff.Q t v := by
  rw [Coeff.den,J_eq,L_eq]; rfl

theorem Q_true (t h : ℝ) : coeff.Q t (rat.lam t h) = rat.Q t h := by rw [Q_eq,Rays.Q_eq]
theorem K_true (t h : ℝ) : coeff.K t (rat.lam t h) = rat.K t h := by rw [K_eq,Rays.K_eq]
theorem den_true (t h : ℝ) : coeff.den t (rat.lam t h) = rat.den t h := by
  rw [den_eq,K_true,Q_true]; rfl

theorem turn_true (t i : ℝ) {h : ℝ} (hh : h ∈ band) :
    coeff.turn t i (rat.lam t h) (i*d1 rat.lam t h) = 0 := by
  rw [Coeff.turn,den_true,Jd_eq,Ld_eq,Q_true,K_true,show coeff.m=Chart.m from rfl,
    rat_good.lam_1 t hh]
  field_simp [(rat_good.den_pos t hh).ne']
  ring

end CertReal

end
end Full77
