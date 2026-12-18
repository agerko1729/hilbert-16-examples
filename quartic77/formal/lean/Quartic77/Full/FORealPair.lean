import Quartic77.Full.FORealAxis
import Quartic77.Full.FOProjective

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
variable {h : ℝ} (t i : ℝ)
local notation "u" => rat.U t h
local notation "v" => rat.W t h
local notation "l" => rat.lam t h
local notation "ld" => i*d1 rat.lam t h
local notation "Qv" => rat.Q t h
local notation "Kv" => rat.K t h
local notation "Av" => A t h
local notation "Ad" => i*rat.cur t h

lemma common_eq (hh : h ∈ band) :
    2*coeff.common t i l ld Av Ad = Qv*Kv^2*i*rat.common t h Av := by
  rw [Coeff.common,K_true,Q_true,omega_true t i h hh,n0_true t i h hh,shift_true]
  simp only [Rays.common,Rays.n,Rays.ab,Rays.corr,Rays.shift,coeff]
  field_simp [(rat_good.Q_pos t hh).ne',(rat_good.K_pos t hh).ne',Chart.m_pos.ne']

lemma pole_eq (b : ℝ) (hh : h∈band) :
    coeff.pole t l Av b = Qv*Kv*(d*(rat.tor t h-Av)-rat.y t h*(rat.te t h-b)) := by
  rw [Coeff.pole,Y_true,K_true,Q_true,todd_true]
  simp only [Rays.tor,Rays.te,Rays.ab,Rays.ev,coeff]
  field_simp [(rat_good.Q_pos t hh).ne',(rat_good.K_pos t hh).ne']
  ring

lemma pair_eq (b : ℝ) (hh : h∈strip) :
    2*coeff.D t l*coeff.common t i l ld Av Ad +
      2*coeff.K t l*coeff.Yd t i l ld*coeff.pole t l Av b =
    Qv*Kv^2*coeff.D t l*i*(density t h-b*logTerm t h) := by
  have hc := common_eq t i (strip_band hh)
  rw [mul_comm 2 (coeff.D t l),mul_assoc (coeff.D t l) 2,hc,K_true,
    Yd_true t i h (strip_band hh),pole_eq t b (strip_band hh),D_true]
  have h₁ := ((h_pos hh).trans_le (rat_clear t hh).1).ne'
  have h₂ := ((h_pos hh).trans_le (rat_clear t hh).2).ne'
  unfold density Rays.pair logTerm
  field_simp
  ring

end CertReal

end
end Full77
