import Quartic77.Full.FORealRay

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal
variable (t i h : ℝ)
local notation "u" => rat.U t h
local notation "v" => rat.W t h
local notation "l" => rat.lam t h
local notation "ld" => i*d1 rat.lam t h
local notation "Qv" => rat.Q t h
local notation "Kv" => rat.K t h

theorem U_true : coeff.U t l = u := by rw [Coeff.U,B1_eq];rfl
theorem W_true : coeff.W t l = v := by rw [Coeff.W,B2_eq];rfl
theorem X_true : coeff.X t l = rat.x t h := by rw [Coeff.X,U_true,W_true];rfl
theorem Y_true : coeff.Y t l = rat.y t h := by
  rw [Coeff.Y,U_true,W_true,Rays.y]
  change c*v-e*u = -e*u+c*v
  ring
theorem D_true : coeff.D t l = d^2-(rat.y t h)^2 := by
  rw [Coeff.D,Y_true]; simp only [Coeff.sq,pow_two]; rfl
theorem shift_true : coeff.shift t l = Aux.shift u v := by
  rw [Coeff.shift,U_true,W_true];rfl
theorem ou_true : coeff.ou t l = ou u v := by
  rw [Coeff.ou,Coeff.os,U_true,W_true,Q_true]
  unfold ou Aux.A2
  simp only [pow_two]
  rfl
theorem ow_true : coeff.ow t l = ow u v := by
  rw [Coeff.ow,Coeff.os,U_true,W_true,Q_true]
  unfold ow Aux.A1
  simp only [pow_two]
  rfl
theorem curl_true : coeff.curl t l = curl u v := by
  rw [Coeff.curl,Q_true,K_true,U_true,W_true,ow_true,ou_true];rfl
theorem todd_true : coeff.todd t l = Aux.T (rat.x t h) - (Data.t0:ℝ) := by
  rw [Coeff.todd,X_true]
  simp only [Coeff.sq,coeff,Aux.T]
  ring

variable (hh : h ∈ band)
include hh

theorem Ud_true : coeff.Ud t i l ld = i*rat.du false t h := by
  change _ = i*d1 rat.U t h
  rw [Coeff.Ud,B1_eq,B1d_eq,rat_good.U_1 t hh];ring
theorem Wd_true : coeff.Wd t i l ld = i*rat.dw false t h := by
  change _ = i*d1 rat.W t h
  rw [Coeff.Wd,B2_eq,B2d_eq,rat_good.W_1 t hh];ring
theorem Yd_true : coeff.Yd t i l ld = i*rat.dy false t h := by
  rw [Coeff.Yd,Ud_true t i h hh,Wd_true t i h hh]
  simp only [coeff,Rays.dy]
  ring
theorem n0_true : coeff.n0 t i l ld =
    i*(ou u v*rat.du false t h+ow u v*rat.dw false t h) := by
  rw [Coeff.n0,Ud_true t i h hh,Wd_true t i h hh,ou_true,ow_true]
  ring
theorem omega_true : coeff.omega t i l ld =
    i*Aux.correction u v (rat.du false t h) (rat.dw false t h) := by
  rw [Coeff.omega,Ud_true t i h hh,Wd_true t i h hh,U_true,W_true,Q_true,K_true]
  simp only [Aux.correction,coeff,Rays.Q,Rays.K]
  ring

theorem gauge_true (Ad : ℝ) :
    coeff.gauge t i l Ad = (2*Qv*Kv*rat.den t h)*(Ad-i*rat.cur t h) := by
  rw [Coeff.gauge,Q_true,K_true,den_true,B1_eq,B2_eq,B1d_eq,B2d_eq,curl_true]
  simp only [Rays.cur,Rays.ab,Rays.det,coeff]
  field_simp [(rat_good.Q_pos t hh).ne',(rat_good.K_pos t hh).ne',(rat_good.den_pos t hh).ne']

end CertReal

end
end Full77
