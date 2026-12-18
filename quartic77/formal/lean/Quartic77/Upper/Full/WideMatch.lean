import Quartic77.Upper.Full.WidePeriod

/-! Agreement of the short and global nominal integrals. -/
namespace Whole77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

theorem short_subset : Full77.band ⊆ band :=
  fun _ hh => ⟨hh.1,by linarith only [hh.2,T_bounds.2]⟩

theorem Z_agree {C : ℝ} (hc : C∈Ioo 1 11) (hh : h∈Full77.band) :
    z C h=Full77.z C h := by
  have he := Full77.Radius.spec hc hh
  exact Radius.unique hc (short_subset hh) ⟨by linarith only [he.1.1],he.1.2⟩ he.2

namespace Short
variable (hh : h∈Full77.band)
include hh

theorem lam (t : ℝ) : ang.lam t h=Full77.ang.lam t h := by
  unfold Rays.lam
  rw [Z_agree (ang_good.C_bounds _) hh]
  rfl

theorem u (t : ℝ) : ang.U t h=Full77.ang.U t h := by rw [Rays.U,lam hh];rfl
theorem w (t : ℝ) : ang.W t h=Full77.ang.W t h := by rw [Rays.W,lam hh];rfl
theorem du (t : ℝ) : ang.du false t h=Full77.ang.du false t h := by
  change deriv (fun t => ang.U t h) t = deriv (fun t => Full77.ang.U t h) t
  simp_rw [u hh]
theorem dw (t : ℝ) : ang.dw false t h=Full77.ang.dw false t h := by
  change deriv (fun t => ang.W t h) t = deriv (fun t => Full77.ang.W t h) t
  simp_rw [w hh]
theorem cur (t : ℝ) : ang.cur t h=Full77.ang.cur t h := by
  simp only [Rays.cur,Rays.ab,Rays.den,Rays.Q,Rays.K,u hh,w hh]
  rfl
theorem odd (t : ℝ) : Whole77.odd t h=Full77.odd t h := by
  unfold Whole77.odd prim
  simp_rw [cur hh]
  rfl

theorem F (t : ℝ) : Whole77.F false t h = Full77.F false t h := by
  simp only [Whole77.F,D,denom,drive,move,extra,factor,gauge,
    Full77.F,Full77.D,Full77.denom,Full77.drive,Full77.move,Full77.extra,Full77.factor,Full77.gauge,
    step,Bool.false_eq_true,if_false,zero_mul,sub_zero,add_zero,mul_one,div_one,odd hh,
    x,Rays.corr,Rays.shift,Rays.n,Rays.ev,Rays.ell,Rays.mu,Rays.ds,Rays.dx,Rays.dy,Rays.dk,
    Rays.x,Rays.y,Rays.ab,Rays.Q,Rays.K,u hh,w hh,du hh,dw hh]
  rfl

theorem nominal : Full77.Scalar.nominal Whole77.F h = Full77.Scalar.nominal Full77.F h := by
  unfold Full77.Scalar.nominal
  simp_rw [F hh]

end Short

open Full77.Upper (bx byRay height)

theorem height_ray {θ h : ℝ} (hh : h∈band) :
    height (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ)=h := by
  have he : Real.log (ang.Q θ h)+Real.log (ang.K θ h)/Chart.m=Chart.T+h := ang_good.height θ hh
  rw [height,Full77.Upper.proj_Q,Full77.Upper.proj_K]
  change Real.log (1-ang.J θ*_)+Real.log (1-ang.L θ*_)/Chart.m-Chart.T=h
  rw [←ang.Q_eq,←ang.K_eq,he];ring

theorem unique_ray {θ h r : ℝ} (hh : h∈band) (hr : 0 < r)
    (hQ : 0 < Chart.Q (r*bx θ) (r*byRay θ)) (hK : 0 < Chart.K (r*bx θ) (r*byRay θ))
    (he : height (r*bx θ) (r*byRay θ)=h) : ang.lam θ h=r := by
  have hv := ang_good.lam_pos θ hh
  have hl : 0 < Chart.Q (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [Full77.Upper.proj_Q]
    change 0 < 1-ang.J θ*_
    rw [←ang.Q_eq]; exact ang_good.Q_pos _ hh
  have hk : 0 < Chart.K (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [Full77.Upper.proj_K]
    change 0 < 1-ang.L θ*_
    rw [←ang.K_eq]; exact ang_good.K_pos _ hh
  have ha := height_ray (θ:=θ) hh
  rcases lt_trichotomy (ang.lam θ h) r with u|u|u
  · exact ((Full77.Upper.height_decreasing θ hv.le u hQ hK).ne (he.trans ha.symm)).elim
  · exact u
  · exact ((Full77.Upper.height_decreasing θ hr.le u hl hk).ne (ha.trans he.symm)).elim

end
end Whole77
