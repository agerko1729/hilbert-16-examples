import Quartic77.Upper.Remainder
import Quartic77.Upper.NearValue
import Quartic77.Upper.ReferenceValue

/-! Quantitative separation from both conics for every periodic orbit of the rational quartic. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ChartLoop
open Clear Ell MeasureTheory
variable {Γ : Set Plane} (l : ChartLoop Γ)
local notation "d" => (Fixed.Data.d:ℝ)
def value (t : ℝ) := prim (l.x t) (l.y t)
def gradient (t : ℝ) := grad (l.x t) (l.y t) (l.V t).1 (l.V t).2

theorem gradient_der (t : ℝ) : HasDerivAt l.value (l.gradient t) t :=
  differential (first_der (l.der t)) (second_der (l.der t))
theorem gradient_c : Continuous l.gradient := by
  have h := l.toLoop.continuous
  have hv := l.cont
  unfold gradient x y grad wallT dM M Ell.normal vU vW Ell.value EllipseRef77.zu EllipseRef77.zw
    Ell.U Ell.V Clear.dk dq K Q tp Fixed.Chart.Q Fixed.Chart.K Fixed.Aux.K Fixed.Aux.Q
    Fixed.Aux.dQ Fixed.Aux.dK Fixed.Aux.T Fixed.Aux.U Fixed.Aux.W
  fun_prop

theorem contradiction (hl : l.small) (p : l.Passage) : False := by
  have hi (t : ℝ) (ht : t ∈ Icc p.a p.b) : |l.Rerr t-l.gradient t| ≤ 10^8*cut*l.rate t :=
    Ell.compare (l.inside t) (l.gate_thin hl (p.good _ ht)) (l.gate_ok (p.good _ ht)).1 _ _
  have hG : Continuous (fun t => l.Rerr t-l.gradient t) := l.Rerr_c.sub l.gradient_c
  have hv := l.period_bound p.lo.le p.ab.le p.hi.le hG (mul_nonneg (by norm_num) cut_pos.le) hi
  have hg := l.gradient_c.intervalIntegrable (μ:=volume) p.a p.b
  rw [intervalIntegral.integral_sub (l.Rerr_c.intervalIntegrable _ _) hg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => l.gradient_der t) hg] at hv
  have hm := l.main_bound hl p
  have hu : |l.value p.a - prim (root p.i) (-d)| ≤ 10^10*cut := contact_error p.in₁ p.cut₁.le
  have hw : |l.value p.b - prim (root p.j) (-d)| ≤ 10^10*cut := contact_error p.in₂ p.cut₂.le
  have ha : |prim (root p.j) (-d) - prim (root p.i) (-d)| ≤ 10^15*cut := by
    rw [abs_le] at hv hm hu hw ⊢
    constructor <;> linarith only [hv.1,hv.2,hm.1,hm.2,hu.1,hu.2,hw.1,hw.2,cut_pos]
  have hb (i j : Bool) (ne : i ≠ j) : dec 30140 ≤ |prim (root j) (-d) - prim (root i) (-d)| := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact lower.trans (le_abs_self _)
    · rw [abs_sub_comm];exact lower.trans (le_abs_self _)
    · exact (ne rfl).elim
  have hf : 10^16*cut ≤ dec 30140 := Clear.small (by decide)
  linarith only [hf,(hb p.i p.j p.ne).trans ha,cut_pos]

theorem not_low (hp : PeriodicOrbit Concrete.system Γ) : ¬l.small := by
  intro h
  obtain ⟨r,h₁,h₂⟩ := l.shifted h
  obtain ⟨p⟩ := r.passage hp h₁ h₂
  exact r.contradiction h₁ p

theorem clearance (hp : PeriodicOrbit Concrete.system Γ) (t : ℝ) :
    dec 36001 < mass (l.x t) (l.y t) := by
  have eq : dec 36001 = g/10 := by
    rw [show dec 36001 = dec 36000 * dec 1 from dec_add 36000 1]
    change g*(1/10)^1=g/10;ring
  rw [eq]
  exact lt_of_not_ge (fun he => l.not_low hp (l.if_low he))

end ChartLoop

theorem clearance {Γ : Set Plane} {P : Plane} (h : PeriodicOrbit Concrete.system Γ) (hP : P ∈ Γ) :
    Clear.dec 36001 < Clear.mass (xy P).1 (xy P).2 := by
  obtain ⟨l⟩ := chart_loop h
  have hi : xy P ∈ range l.z := by rw [l.image_eq];exact mem_image_of_mem _ hP
  obtain ⟨t,ht⟩ := hi
  rw [←ht]; exact l.clearance h t

end
end Quartic77.Upper
