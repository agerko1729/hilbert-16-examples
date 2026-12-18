import Quartic77.Upper.TauForm
import Quartic77.Upper.Full.Invert
import Quartic77.Upper.Full.Clearance

/-! The cap below the tangency cannot contain a periodic orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

open Cap77 (eps eps_pos)
open Clear (dec energy Safe)
open Full77.Upper (height)
abbrev η := dec 4000
theorem ηp : 0 < η := Clear.dec_pos _
theorem e_eta : (10:ℝ)^50000*eps ≤ η := Clear.esmall _ _ (by decide)
theorem e_tiny : (10:ℝ)^12*eps ≤ η := Clear.esmall _ _ (by decide)

theorem full (x y : ℝ) : energy x y = Chart.T+height x y+eps*Real.log (Clear.L y) := by
  unfold energy height Clear.Q Clear.K
  rw [Chart.m_eq]
  ring

theorem plane {x y : ℝ} (h : Safe x y) (hk : 0 < Clear.K x y) :
    height x y + ((x-(Input.xi:ℝ))^2+(Clear.L y)^2) ≤ max (Clear.L y) 0 := by
  exact le_sub_iff_add_le.mp (Full77.Upper.Clearance.plane x y h.posQ hk)

theorem raw_off {x y : ℝ} (h : Safe x y) : energy x y ≤ Chart.T+height x y+η := by
  have he := Real.log_le_sub_one_of_pos (abs_pos.mpr h.off)
  rw [Real.log_abs] at he
  have hv : Real.log (Clear.L y) ≤ 2 := by linarith only [he,h.disk.Lsmall]
  rw [full]
  linarith only [mul_le_mul_of_nonneg_left hv eps_pos.le,e_tiny,eps_pos]

theorem raw_on {x y : ℝ} (h : Safe x y) (hk : 0 < Clear.K x y) :
    height x y ≤ max (energy x y-Chart.T) 0+η := by
  rcases le_total (eps^2) |Clear.L y| with hh|hh
  · have hy := Clear.log_eps2.trans (Real.log_le_log (pow_pos eps_pos _) hh)
    rw [Real.log_abs] at hy
    linarith only [mul_le_mul_of_nonneg_left hy eps_pos.le,e_tiny,eps_pos,full x y,le_max_left (energy x y-Chart.T) 0]
  have hu : max (Clear.L y) 0 ≤ eps^2 := max_le ((le_abs_self _).trans hh) (sq_nonneg _)
  have hv := plane h hk
  have he : eps^2 ≤ η := by nlinarith only [eps_pos,eps_small,e_tiny]
  linarith only [hv,hu,he,sq_nonneg (x-(Input.xi:ℝ)),sq_nonneg (Clear.L y),le_max_right (energy x y-Chart.T) 0]

variable {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
  (hk : ∀ t, 0 < Clear.K (l.x t) (l.y t))
include hp hk

theorem above {t : ℝ} (ht : Chart.T-3*η ≤ energy (l.x t) (l.y t)) :
    ∀ i, 0 < Clear.L (l.y i) := by
  obtain ⟨s,hs,ho⟩ := l.sign
  rcases le_total 0 s with h|h
  · exact fun j => pos_of_mul_pos_right (ho j) h
  exfalso
  have box (i : ℝ) : |l.x i - (Input.xi:ℝ)| < dec 380 ∧ |Clear.L (l.y i)| < dec 380 := by
    have hv := plane (l.safe hp i) (hk i)
    have hy := neg_of_mul_pos_right (ho i) h
    rw [max_eq_right hy.le] at hv
    have hg := (l.energy_osc hp i t).trans e_eta
    have hr := raw_off (l.safe hp i)
    have hsq : (l.x i-(Input.xi:ℝ))^2 + (Clear.L (l.y i))^2 ≤ 5*η := by
      linarith only [hv,(abs_le.mp hg).1,hr,ht]
    have hh : 5*η < (dec 380)^2 := by
      rw [←Clear.dec_mul]
      have hi : 10^1*η ≤ dec (380*2) := Clear.small (by decide)
      linarith only [hi,ηp]
    have hh' (v w : ℝ) (h : v^2+w^2 ≤ 5*η) : |v| < dec 380 := by
      nlinarith only [h,hh,sq_nonneg w,Clear.dec_pos 380,sq_abs v]
    exact ⟨hh' _ _ hsq,hh' _ _ (by rw [add_comm];exact hsq)⟩
  exact avoid_box l hp (fun i => (box i).1) (fun i => (box i).2.le)

theorem narrow {t : ℝ} (ht : |energy (l.x t) (l.y t)-Chart.T| ≤ 3*η) (i : ℝ) :
    |height (l.x i) (l.y i)| ≤ 5*η := by
  have hg := (l.energy_osc hp i t).trans e_eta
  have hu : max (energy (l.x i) (l.y i)-Chart.T) 0 ≤ 4*η :=
    max_le (by linarith only [(abs_le.mp ht).2,(abs_le.mp hg).2]) (by linarith only [ηp])
  have h₁ := raw_on (l.safe hp i) (hk i)
  have h₂ := raw_off (l.safe hp i)
  rw [abs_le]
  constructor <;> linarith only [hu,h₁,h₂,(abs_le.mp ht).1,(abs_le.mp hg).1]

end Tau

end
end Quartic77.Upper
