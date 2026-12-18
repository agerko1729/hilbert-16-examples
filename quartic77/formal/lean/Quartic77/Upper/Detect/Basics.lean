import Quartic77.Upper.TouchSmall
import Quartic77.Upper.ExactDifferential
import Quartic77.Exterior.PeakNominal

/-! Energy bounds shared by all comparisons outside the ellipse. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

abbrev U := Fixed.Aux.U
abbrev W := Fixed.Aux.W
abbrev L := Clear.L
abbrev Q := Clear.Q
abbrev K := Clear.K
def f (x y : ℝ) := Real.log (Q x y) + Real.log (K x y)/m
def E (x y : ℝ) := Clear.energy x y
def clip := dec 40000000
def drift := dec 50000000
theorem cp : 0 < clip := dec_pos _
theorem dp : 0 < drift := dec_pos _
theorem E_eq (x y : ℝ) : E x y = f x y + eps*Real.log (L y) := by
  rw [f,Chart.m_eq];rfl
variable {x y F : ℝ}
structure Spot (F x y : ℝ) : Prop extends Clear.Safe x y where
  negative : K x y < 0
  lowerF : -30 < F
  upperF : F ≤ 0
  near : |E x y-F| ≤ drift

namespace Spot
variable (h : Spot F x y)
include h
theorem raw : F-2*drift ≤ f x y := by
  have hl := Real.log_le_sub_one_of_pos (abs_pos.mpr h.off)
  rw [Real.log_abs] at hl
  have hu : Real.log (L y) ≤ 3 := by linarith only [hl,h.disk.Lsmall]
  have ht : 10^1*eps ≤ drift := esmall _ _ (by decide)
  linarith only [(abs_le.mp h.near).1,mul_le_mul_of_nonneg_left hu eps_pos.le,ht,E_eq x y,eps_pos]
theorem reg (hg : eps^2 ≤ |L y|) : |f x y-F| ≤ 2*drift := by
  have hy := Clear.log_eps2.trans (Real.log_le_log (pow_pos eps_pos _) hg)
  rw [Real.log_abs] at hy
  have ht : 10^12*eps ≤ drift := esmall _ _ (by decide)
  rw [abs_le]
  constructor
  · linarith only [h.raw]
  · linarith only [(abs_le.mp h.near).2,mul_le_mul_of_nonneg_left hy eps_pos.le,ht,eps_pos,E_eq x y]
end Spot

theorem tiny : eps^2 ≤ clip := by
  have hg : eps ≤ clip := Clear.eps_le (by decide)
  nlinarith only [hg,eps_pos,Full77.Touch.e1]

structure Track {Γ : Set Plane} (l : ChartLoop Γ) (F : ℝ) : Prop where
  periodic : PeriodicOrbit Concrete.system Γ
  point : ∀ t, Spot F (l.x t) (l.y t)
namespace Track
variable {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
  (hk : ∀ t, K (l.x t) (l.y t) < 0)
include hp hk

theorem start (u : ℝ) : Track l (E (l.x u) (l.y u)) := by
  have ha := l.safe hp u
  have he : -30 < E (l.x u) (l.y u) := lt_trans (by norm_num) ha.floor
  refine ⟨hp,fun t => ⟨l.safe hp t,hk t,he,ha.ceiling.le,?_⟩⟩
  exact (l.energy_osc hp t u).trans (esmall _ _ (by decide))
end Track
end Detect

end
end Quartic77.Upper
