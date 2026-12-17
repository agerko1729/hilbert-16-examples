import Quartic77.Upper.Full.BroadFormula

/-! The normalized conics and their angular derivatives. -/
namespace Whole77.Broad
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

def k (h : ℝ) := coeff (r h)
variable (t h : ℝ)

theorem kscale : (k h).scale = l h^2 := by unfold k coeff r;ring
theorem cB1 : (k h).B1 t = rat.B₁ t := by unfold Coeff.B1 Coeff.sq k coeff rat;ring
theorem cB2 : (k h).B2 t = rat.B₂ t := by unfold Coeff.B2 Coeff.sq k coeff rat;ring
theorem cJ : (k h).J t = rat.J t := by rw [Coeff.J,cB1,cB2,Rays.J];unfold Coeff.sq;ring
theorem cL : (k h).L t = rat.L t := by rw [Coeff.L,cB1,cB2,Rays.L];unfold Coeff.sq k coeff;ring
theorem cB1d : (k h).B1d t 1 = deriv rat.B₁ t := by rw [(rat_B₁ t).deriv];unfold Coeff.B1d k coeff;ring
theorem cB2d : (k h).B2d t 1 = deriv rat.B₂ t := by rw [(rat_B₂ t).deriv];unfold Coeff.B2d k coeff;ring
theorem cJd : (k h).Jd t 1 = deriv rat.J t := by
  have he := (((rat_B₁ t).pow 2).add ((rat_B₂ t).pow 2)).deriv
  change deriv rat.J t=_ at he
  rw [he,Coeff.Jd,cB1,cB2,cB1d,cB2d,(rat_B₁ t).deriv,(rat_B₂ t).deriv]
  ring
theorem cLd : (k h).Ld t 1 = deriv rat.L t := by
  have he := ((((rat_B₁ t).pow 2).const_mul p).add (((rat_B₂ t).pow 2).const_mul q)).deriv
  change deriv rat.L t=_ at he
  rw [he,Coeff.Ld,cB1,cB2,cB1d,cB2d,(rat_B₁ t).deriv,(rat_B₂ t).deriv]
  unfold k coeff;ring

variable {h} (hh : h∈strip)
include hh
theorem normalized_md : l h*md t h=d1 rat.lam t h :=
  mul_div_cancel₀ _ (l_pos hh).ne'
theorem normalized_g : l h*g t h=A t h := mul_div_cancel₀ _ (l_pos hh).ne'
theorem normalized_gd : l h*gd t h=rat.cur t h := mul_div_cancel₀ _ (l_pos hh).ne'

theorem cQ : (k h).Q t (m t h) = rat.Q t h := by
  rw [Coeff.Q,kscale,cJ,Rays.Q_eq,←normalized hh]
  unfold Coeff.sq;ring
theorem cK : (k h).K t (m t h) = rat.K t h := by
  rw [Coeff.K,kscale,cL,Rays.K_eq,←normalized hh]
  unfold Coeff.sq;ring
theorem cDen : (k h).den t (m t h)=rat.den t h := by
  rw [Coeff.den,cJ,cK t hh,cL,cQ t hh]
  rfl

theorem turned : (k h).turn t 1 (m t h) (md t h) = 0 := by
  have hc := rat_good.lam_1 t (strip_band hh)
  rw [eq_div_iff (mul_ne_zero (by norm_num) (rat_good.den_pos t (strip_band hh)).ne'),
    ←normalized_md t hh,←normalized hh t] at hc
  rw [Coeff.turn,cDen t hh,cJd,cLd,cK t hh,cQ t hh,show (k h).m=Chart.m from rfl]
  apply mul_left_cancel₀ (l_pos hh).ne'
  linear_combination hc

theorem cU : l h*(k h).U t (m t h) = rat.U t h := by
  rw [Coeff.U,cB1,←mul_assoc,normalized hh];rfl
theorem cUd : l h*(k h).Ud t 1 (m t h) (md t h) = rat.du false t h := by
  change _=d1 rat.U t h
  rw [rat_good.U_1 _ (strip_band hh),Coeff.Ud,cB1,cB1d,←normalized hh t,←normalized_md t hh]
  ring
theorem cW : l h*(k h).W t (m t h) = rat.W t h := by
  rw [Coeff.W,cB2,←mul_assoc,normalized hh];rfl
theorem cWd : l h*(k h).Wd t 1 (m t h) (md t h) = rat.dw false t h := by
  change _=d1 rat.W t h
  rw [rat_good.W_1 _ (strip_band hh),Coeff.Wd,cB2,cB2d,←normalized hh t,←normalized_md t hh]
  ring
theorem cX : l h*(k h).X t (m t h) = rat.x t h := by
  rw [Coeff.X,Rays.x,←cU t hh,←cW t hh,show (k h).c=c from rfl,show (k h).e=e from rfl]
  ring
theorem cY : l h*(k h).Y t (m t h) = rat.y t h := by
  rw [Coeff.Y,Rays.y,←cU t hh,←cW t hh,show (k h).c=c from rfl,show (k h).e=e from rfl]
  ring
theorem cYd : l h*(k h).Yd t 1 (m t h) (md t h)=rat.dy false t h := by
  rw [Coeff.Yd,Rays.dy,←cUd t hh,←cWd t hh,show (k h).c=c from rfl,show (k h).e=e from rfl]
  ring
theorem cD : (k h).D t (m t h) = d^2-rat.y t h^2 := by
  rw [Coeff.D,kscale,←cY t hh,show (k h).d=d from rfl]
  unfold Coeff.sq;ring

end
end Whole77.Broad
