import Quartic77.Upper.Tilt
import Quartic77.Macro.RCFormulaMoment

/-! Two coordinate primitives for the reference ellipse. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Ell
open Clear
open EllipseRef77 (zu zw A)
open Set MeasureTheory
local notation "a₀" => (Data.a0:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₂" => (Data.a2:ℝ)
local notation "a₃" => (Data.a3:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)

abbrev B := EllipseRef77.L
theorem bp : 1 ≤ p := by linarith only [Chart.p_bounds.1]
theorem bq : 1 ≤ q := by linarith only [Chart.q_bounds.1]
theorem np : p ≠ 0 := by linarith only [bp]
theorem nq : q ≠ 0 := by linarith only [bq]
theorem hbA : |A| ≤ 1 := by
  rw [abs_of_pos EllipseRef77.A_pos]
  unfold A
  linarith only [show 0 ≤ 1/q by have h := bq;positivity]
theorem hbB : |B| ≤ 1 := by
  rw [abs_of_pos EllipseRef77.L_pos]
  change 1-1/p ≤ _
  linarith only [show 0 ≤ 1/p by have h := bp;positivity]

theorem Qu (u w : ℝ) : Fixed.Aux.Q u w = zu u + Fixed.Aux.K u w/q := by
  unfold Fixed.Aux.Q Fixed.Aux.K zu A Dyadic.ChordForm.delta
  have h := nq
  generalize q = v at h ⊢
  field_simp;ring
theorem Qw (u w : ℝ) : Fixed.Aux.Q u w = zw w + Fixed.Aux.K u w/p := by
  unfold Fixed.Aux.Q Fixed.Aux.K zw EllipseRef77.L Dyadic.ChordForm.delta
  have h := np
  generalize p = v at h ⊢
  field_simp;ring

theorem reduce {c : ℝ} (hc : 1 ≤ c) (k : ℝ) : |k/c| ≤ |k| := by
  rw [abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one hc)]
  exact div_le_self (abs_nonneg _) hc

theorem Qhigh (hh : K x y ≤ 1/10000) : Q x y ≤ 95/100 := by
  have h₁ := mul_nonneg (show 0 ≤ 11-p by linarith only [Chart.p_bounds.2]) (sq_nonneg (Fixed.Aux.U x y))
  have h₂ := mul_nonneg (show 0 ≤ 11-q by linarith only [Chart.q_bounds.2]) (sq_nonneg (Fixed.Aux.W x y))
  unfold K Chart.K Fixed.Aux.K at hh
  unfold Q Chart.Q Fixed.Aux.Q
  linarith only [hh,h₁,h₂]

theorem axes (hh : |K x y| ≤ 1/10000) : |Q x y| ≤ 1 ∧ |zu (Fixed.Aux.U x y)| ≤ 1 ∧ |zw (Fixed.Aux.W x y)| ≤ 1 := by
  have hu : Q x y = zu (Fixed.Aux.U x y) + K x y/q := Qu _ _
  have hw : Q x y = zw (Fixed.Aux.W x y) + K x y/p := Qw _ _
  have h₁ := abs_le.mp ((reduce bq _).trans hh)
  have h₂ := abs_le.mp ((reduce bp _).trans hh)
  have ha := gapQ (show -1/10000 ≤ K x y by linarith only [(abs_le.mp hh).1])
  have hb := Qhigh (abs_le.mp hh).2
  simp only [abs_le]
  repeat' constructor
  all_goals linarith only [ha,hb,hu,hw,h₁.1,h₁.2,h₂.1,h₂.2]

def value (a b z : ℝ) := z^2788*(a+b*z)
def vU := value a₃ (a₄+a₅*A)
def vW := value a₀ (a₁+a₂*B)
def normal (u w : ℝ) := (a₂*w/p - a₅*u/q)/2
def M (z u w : ℝ) := z^2788*((Data.g:ℝ)+z*normal u w)
def dM (z u w k i j : ℝ) :=
  2788*z^2787*k*((Data.g:ℝ)+z*normal u w) + z^2788*(k*normal u w+z*normal i j)

theorem strip_eq (u w i j : ℝ) :
    Fixed.Aux.Q u w^2788*Fixed.Aux.omega u w i j =
      vW (Fixed.Aux.Q u w)*j-vU (Fixed.Aux.Q u w)*i - M (Fixed.Aux.Q u w) u w*Fixed.Aux.dK u w i j +
      Fixed.Aux.Q u w^2788*(Fixed.Aux.Q u w)*Fixed.Aux.K u w*(a₂*j/p-a₅*i/q) := by
  generalize ht : Fixed.Aux.Q u w^2788 = t
  unfold Fixed.Aux.omega Fixed.Aux.A1 Fixed.Aux.A2 vW vU value M normal
  rw [ht]
  unfold A B EllipseRef77.L Fixed.Aux.K Fixed.Aux.Q Fixed.Aux.dK Fixed.Aux.dQ
  have h₁ := np
  have h₂ := nq
  generalize p = v at h₁ ⊢
  generalize q = z at h₂ ⊢
  field_simp
  ring

end Ell

end
end Quartic77.Upper
