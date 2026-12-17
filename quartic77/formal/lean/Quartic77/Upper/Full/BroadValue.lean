import Quartic77.Upper.Full.BroadMotion

/-! Identity of the normalized moment and its polynomial numerator. -/
namespace Whole77.Broad
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (t : ℝ) {h : ℝ} (hh : h∈strip)
include hh
theorem cou : (k h).ou t (m t h) = ou (rat.U t h) (rat.W t h) := by
  unfold Coeff.ou Coeff.os ou Aux.A2
  rw [show Aux.Q (rat.U t h) (rat.W t h)=rat.Q t h from rfl]
  simp only [cQ t hh,kscale,←cU t hh,←cW t hh,Coeff.sq]
  unfold k coeff
  ring
theorem cow : (k h).ow t (m t h) = ow (rat.U t h) (rat.W t h) := by
  unfold Coeff.ow Coeff.os ow Aux.A1
  rw [show Aux.Q (rat.U t h) (rat.W t h)=rat.Q t h from rfl]
  simp only [cQ t hh,kscale,←cU t hh,←cW t hh,Coeff.sq]
  unfold k coeff
  ring
theorem ccurl : l h*(k h).curl t (m t h) = curl (rat.U t h) (rat.W t h) := by
  unfold Coeff.curl curl
  rw [show Aux.Q (rat.U t h) (rat.W t h)=rat.Q t h from rfl,
    show Aux.K (rat.U t h) (rat.W t h)=rat.K t h from rfl]
  simp only [cQ t hh,cK t hh,←cou t hh,←cow t hh]
  rw [←cU t hh,←cW t hh]
  unfold k coeff
  ring

theorem guided : (k h).gauge t 1 (m t h) (gd t h)=0 := by
  have hd : 2*rat.ab t h*rat.den t h ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero (rat_good.Q_pos t (strip_band hh)).ne' (rat_good.K_pos t (strip_band hh)).ne'))
    (rat_good.den_pos t (strip_band hh)).ne'
  have he := normalized_gd t hh
  rw [Rays.cur,eq_div_iff hd,Rays.det,Rays.ab,←ccurl t hh] at he
  rw [Coeff.gauge,cQ t hh,cK t hh,cDen t hh,cB1,cB2,cB1d,cB2d,show (k h).m=Chart.m from rfl]
  apply mul_left_cancel₀ (l_pos hh).ne'
  linear_combination he

theorem cN : l h*(k h).n0 t 1 (m t h) (md t h) = rat.n false t h*rat.ab t h := by
  have ha : rat.ab t h≠0 := mul_ne_zero (rat_good.Q_pos t (strip_band hh)).ne' (rat_good.K_pos t (strip_band hh)).ne'
  rw [Rays.n,div_mul_cancel₀ _ ha,Coeff.n0,cou t hh,cow t hh,←cUd t hh,←cWd t hh]
  ring
theorem cShift : l h*(k h).shift t (m t h) = rat.shift t h*rat.K t h := by
  rw [Rays.shift,div_mul_cancel₀ _ (rat_good.K_pos t (strip_band hh)).ne',Aux.shift,
    Coeff.shift,←cU t hh,←cW t hh]
  unfold k coeff;ring
theorem cOmega : l h^2*(k h).omega t 1 (m t h) (md t h)=rat.corr false t h*rat.ab t h := by
  have ha : rat.ab t h≠0 := mul_ne_zero (rat_good.Q_pos t (strip_band hh)).ne' (rat_good.K_pos t (strip_band hh)).ne'
  rw [Rays.corr,div_mul_cancel₀ _ ha,Aux.correction,show Aux.Q (rat.U t h) (rat.W t h)=rat.Q t h from rfl,
    show Aux.K (rat.U t h) (rat.W t h)=rat.K t h from rfl,Coeff.omega,cQ t hh,cK t hh,
    ←cU t hh,←cW t hh,←cUd t hh,←cWd t hh]
  unfold k coeff;ring
theorem cOdd : l h*(k h).todd t (m t h)=rat.tor t h*rat.ab t h := by
  have ha : rat.ab t h≠0 := mul_ne_zero (rat_good.Q_pos t (strip_band hh)).ne' (rat_good.K_pos t (strip_band hh)).ne'
  rw [Rays.tor,div_mul_cancel₀ _ ha,Aux.T,←cX t hh,Coeff.todd,kscale]
  unfold k coeff Coeff.sq;ring
theorem cEven : rat.te t h*rat.ab t h = (Data.t0:ℝ)+(Data.g:ℝ)*Chart.m*rat.K t h := by
  have hq := (rat_good.Q_pos t (strip_band hh)).ne'
  have hk := (rat_good.K_pos t (strip_band hh)).ne'
  unfold Rays.te Rays.ev Rays.ab
  field_simp
  ring

theorem cCommon : 2*l h^2*(k h).common t 1 (m t h) (md t h) (g t h) (gd t h) =
    rat.ab t h*rat.K t h*rat.common t h (A t h) := by
  rw [Coeff.common,cQ t hh,cK t hh,show (k h).gamma=gamma from rfl,show (k h).nu=Chart.m⁻¹ from rfl,
    Rays.common,←normalized_g t hh,←normalized_gd t hh]
  have ha := cN t hh
  have hb := cShift t hh
  have hc := cOmega t hh
  rw [←show rat.ab t h=rat.Q t h*rat.K t h from rfl, div_eq_mul_inv]
  linear_combination 2*rat.K t h*hc + 2*(gamma*l h*g t h*rat.K t h-l h*(k h).shift t (m t h))*ha +
    2*rat.ab t h*(l h*gd t h*Chart.m⁻¹-rat.n false t h)*hb

theorem cPole (b : ℝ) : l h*(k h).pole t (m t h) (g t h) b =
    rat.ab t h*(d*(rat.tor t h-A t h)-rat.y t h*(rat.te t h-b)) := by
  rw [Coeff.pole,cQ t hh,cK t hh,show (k h).d=d from rfl,show (k h).g=(Data.g:ℝ) from rfl,
    show (k h).t0=(Data.t0:ℝ) from rfl,show (k h).m=Chart.m from rfl,←cEven t hh,
    ←show rat.ab t h=rat.Q t h*rat.K t h from rfl,←cY t hh,←normalized_g t hh]
  linear_combination d*cOdd t hh

def dlog (t h : ℝ) := rat.dy false t h/(d+rat.y t h) - rat.dy false t h/(d-rat.y t h)
def smooth (t h b : ℝ) := (density t h-b*dlog t h)/l h^2

theorem sides : d+rat.y t h≠0 ∧ d-rat.y t h≠0 := by
  have hx : 0 < d^2-rat.y t h^2 := (div_pos (hcompressed hh) (by norm_num)).trans_le (wall hh t)
  rw [show d^2-rat.y t h^2=(d+rat.y t h)*(d-rat.y t h) by ring] at hx
  exact mul_ne_zero_iff.mp hx.ne'

theorem smooth_eq (b : ℝ) :
    (d^2-rat.y t h^2)*(l h^2*smooth t h b) = (d^2-rat.y t h^2)*rat.common t h (A t h)+
      2*rat.dy false t h*(d*(rat.tor t h-A t h)-rat.y t h*(rat.te t h-b)) := by
  obtain ⟨ha,hb⟩ := sides t hh
  rw [smooth,mul_div_cancel₀ _ (pow_ne_zero _ (l_pos hh).ne'),density,Rays.pair,dlog]
  field_simp
  ring

theorem numerator (b : ℝ) :
    (k h).Q t (m t h)*((k h).K t (m t h))^2*(k h).D t (m t h)*smooth t h b =
      2*(k h).D t (m t h)*(k h).common t 1 (m t h) (md t h) (g t h) (gd t h)+
      2*(k h).K t (m t h)*(k h).Yd t 1 (m t h) (md t h)*(k h).pole t (m t h) (g t h) b := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (l_pos hh).ne')
  rw [cQ t hh,cK t hh,cD t hh]
  have h₁ := smooth_eq t hh b
  have h₂ := cCommon t hh
  have h₃ := cPole t hh b
  rw [Rays.ab] at h₂ h₃
  rw [←cYd t hh] at h₁
  linear_combination rat.Q t h*rat.K t h^2*h₁ - (d^2-rat.y t h^2)*h₂ -
    2*rat.K t h*l h*(k h).Yd t 1 (m t h) (md t h)*h₃
end
end Whole77.Broad
