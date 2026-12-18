import Quartic77.Upper.TouchGauge
import Quartic77.Full.FOLamControl
import Quartic77.Full.FOGaugeCtrlBase
import Quartic77.Upper.Height

/-! Coordinates and tangent vectors on the uncut angular band. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable (t : ℝ) {h : ℝ}
def L (t h : ℝ) := Aux.L (y t h)
def jac (t h : ℝ) := Chart.m*ang.J t*ang.ab t h/(2*ang.den t h)
def rad (t h : ℝ) := Chart.m*ang.ab t h/(2*ang.lam t h^2*ang.den t h)
def fu (t h : ℝ) := -2*(U t h)*(1/(Q t h)+p/(Chart.m*K t h))
def fw (t h : ℝ) := -2*(W t h)*(1/(Q t h)+q/(Chart.m*K t h))

theorem qxy (h : ℝ) : Chart.Q (x t h) (y t h) = Q t h := by
  simp only [Chart.Q,Rays.Uid,Rays.Wid];rfl
theorem kxy (h : ℝ) : Chart.K (x t h) (y t h) = K t h := by
  simp only [Chart.K,Rays.Uid,Rays.Wid];rfl
variable (hh : h ∈ band)
include hh

theorem bounds : 1/2 ≤ Q t h ∧ Q t h ≤ 1 ∧ 1/20 ≤ K t h ∧ K t h ≤ 1 := by
  have hm := ang_good.QK_bounds t hh
  exact ⟨(by linarith only [hm.1]),hm.2.1,(by linarith only [hm.2.2.1]),hm.2.2.2⟩

theorem disk : Quartic77.Upper.Disk (x t h) (y t h) := by
  have hi := (bounds t hh).1
  rw [←qxy,Chart.Q_formula] at hi
  exact (show x t h^2+y t h^2 ≤ 3 by linarith only [hi])
theorem rot : Quartic77.Upper.Disk (U t h) (W t h) := by
  simpa only [Rays.Uid,Rays.Wid] using (disk t hh).rot

theorem dir (i : Bool) : fu t h*ang.du i t h + fw t h*ang.dw i t h = tag i := by
  rw [←ang_good.height_dir t hh i]
  unfold fu fw Rays.dq Rays.dk Aux.dQ Aux.dK
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem turn : ang.du false t h*ang.dw true t h-ang.dw false t h*ang.du true t h = jac t h := by
  rw [ang_good.jac t hh, Gauge.jac,←ang_J t];rfl
theorem horizontal : ang.du false t h = fw t h*jac t h ∧ ang.dw false t h = -fu t h*jac t h := by
  have h₁ := dir t hh false
  have h₂ := dir t hh true
  rw [show tag false=0 from rfl] at h₁
  rw [show tag true=1 from rfl] at h₂
  rw [←turn t hh]
  constructor
  · linear_combination ang.du true t h*h₁ - ang.du false t h*h₂
  · linear_combination ang.dw true t h*h₁ - ang.dw false t h*h₂
theorem vertical : ang.du true t h = -rad t h*U t h ∧ ang.dw true t h = -rad t h*W t h := by
  have he : d2 ang.lam t h = -rad t h*ang.lam t h := by
    rw [ang_good.lam_2 t hh,rad,Rays.ab]
    field_simp [(ang_good.lam_pos t hh).ne',(ang_good.den_pos t hh).ne']
  change d2 ang.U t h = -rad t h*(ang.lam t h*_) ∧ d2 ang.W t h = -rad t h*(ang.lam t h*_)
  rw [ang_good.U_2 t hh,ang_good.W_2 t hh,he]
  constructor <;> ring
theorem rise : ang.dy true t h = -rad t h*y t h := by
  rw [Rays.dy,(vertical t hh).1,(vertical t hh).2]
  unfold y Rays.y;ring

theorem ranges : 1/100 ≤ ang.ab t h ∧ ang.ab t h ≤ 1 ∧ 1 ≤ ang.den t h ∧ ang.den t h ≤ 4000 := by
  obtain ⟨a,b,c,d⟩ := bounds t hh
  have hu := ang_safe t hh
  have h₁ := mul_le_mul a c (by norm_num) (by linarith only [a])
  have h₂ := mul_le_mul b d (by linarith only [c]) (by norm_num)
  have h₃ := mul_le_mul hu.Jlo c (by norm_num) hu.J_pos.le
  have h₄ := mul_le_mul hu.Jhi d (by linarith only [c]) (by norm_num)
  have h₅ := mul_le_mul hu.Lhi b (by linarith only [a]) (by norm_num)
  have h₆ := mul_nonneg hu.Llo (le_trans (by norm_num) a)
  unfold Rays.ab Rays.den
  rw [Chart.m_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem jac_b : 1/10^4 ≤ jac t h ∧ jac t h ≤ 10^4 := by
  obtain ⟨a,b,c,d⟩ := ranges t hh
  have hu := ang_safe t hh
  have h₁ := mul_le_mul hu.Jlo a (by norm_num) hu.J_pos.le
  have h₂ := mul_le_mul hu.Jhi b (by linarith only [a]) (by norm_num)
  have hv : 0 < 2*ang.den t h := by linarith only [c]
  unfold jac
  rw [le_div_iff₀ hv,div_le_iff₀ hv,Chart.m_eq]
  constructor <;> linarith only [h₁,h₂,c,d]

theorem rad_b : 1/10^4 ≤ rad t h ∧ rad t h ≤ 10^4 := by
  obtain ⟨a,b,c,d⟩ := ranges t hh
  have hu := ang_safe t hh
  have hv : 3/10 ≤ 2*ang.lam t h^2 := by nlinarith only [hu.vlo]
  have hw : 2*ang.lam t h^2 ≤ 3 := by nlinarith only [hu.vlo,hu.vhi]
  have h₁ := mul_le_mul hv c (by norm_num) (by linarith only [hv])
  have h₂ := mul_le_mul hw d (by linarith only [c]) (by norm_num)
  have h₃ : 0 < 2*ang.lam t h^2*ang.den t h := by linarith only [h₁]
  unfold rad
  rw [le_div_iff₀ h₃,div_le_iff₀ h₃,Chart.m_eq]
  constructor <;> linarith only [h₁,h₂,a,b]

end
end Full77.Touch
