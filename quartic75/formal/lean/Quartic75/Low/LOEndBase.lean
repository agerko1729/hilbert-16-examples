import Quartic75.Low.LOEndBox
import Quartic75.Low.LOContact

/-! # The two zeros of the ellipse on the cut -/
namespace LowChord
open Quartic75 Dyadic Set
export EllipseRef (epX)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

theorem Q_eq (s : ℝ) : Q s = 1-(Data.d:ℝ)^2-s^2 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  ring
theorem K_eq (s : ℝ) : K s = K 0+2*Contact.b*s-Contact.a*s^2 := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.b Contact.a
  ring

namespace Bounds
def aI := (pI.mul (sqI cI)).add (qI.mul (sqI eI))
def bI := (((subI qI pI).mul cI).mul eI).mul dI
def k0I := subI (subI (numI 1) (pI.mul (sqI (eI.mul dI)))) (qI.mul (sqI (cI.mul dI)))
def QI (t : Box) := subI (subI (numI 1) (sqI dI)) (sqI t)
def KdI (t : Box) := (numI 2).mul (subI bI (aI.mul t))
def QdI (t : Box) := (numI 2).neg.mul t
def XI (i : Bool) (t : Box) := if i then (cI.mul t).add (eI.mul dI) else subI (eI.mul t) (cI.mul dI)
def EI (j : Bool) := if j then intI 904253067799 904253067802 (10^12)
  else intI (-116738569080) (-116738569077) (10^12)
private def rootI := intI 130528383367503 130528383367505 (10^14)

theorem aF : Fit aI Contact.a := (pF.mul cF.sq).add (qF.mul eF.sq)
theorem bF : Fit bI Contact.b := (((qF.sub pF).mul cF).mul eF).mul dF
theorem k0F : Fit k0I (K 0) := by
  rw [show K 0 = 1-(Data.p:ℝ)*((Data.e:ℝ)*Data.d)^2-(Data.q:ℝ)*((Data.c:ℝ)*Data.d)^2 by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W; ring]
  exact (oneF.sub (pF.mul (eF.mul dF).sq)).sub (qF.mul (cF.mul dF).sq)

variable {z : Box} {s : ℝ}
theorem QF (h : Fit z s) : Fit (QI z) (Q s) := by
  rw [Q_eq]
  exact (oneF.sub dF.sq).sub h.sq
theorem KdF (h : Fit z s) : Fit (KdI z) (K' s) := twoF.mul (bF.sub (aF.mul h))
theorem QdF (h : Fit z s) : Fit (QdI z) (Q' s) := twoF.neg.mul h
theorem XF (i : Bool) (h : Fit z s) : Fit (XI i z) (X i s) := by
  cases i
  · rw [show X false s = (Data.e:ℝ)*s-(Data.c:ℝ)*Data.d by
      change _ * s + _ * _ = _; ring]
    exact (eF.mul h).sub (cF.mul dF)
  · rw [show X true s = (Data.c:ℝ)*s+(Data.e:ℝ)*Data.d by
      change _ * s - _ * _ = _; ring]
    exact (cF.mul h).add (eF.mul dF)

theorem EF (j : Bool) : Fit (EI j) (epX j) := by
  have hd := (bF.sq.add (aF.mul k0F)).sqrt rootI (by decide +kernel)
  have hp : 0 < aI.lo := by decide +kernel
  cases j <;> simp only [epX,Bool.false_eq_true,if_false,if_true,neg_one_mul,_root_.one_mul]
  · exact ((bF.add hd.neg).div aF hp).mono (EI false) (by decide +kernel)
  · exact ((bF.add hd).div aF hp).mono (EI true) (by decide +kernel)
end Bounds

theorem ep_left : -1167386/10^7 ≤ epX false ∧ epX false ≤ -1167385/10^7 := by
  have h := (Bounds.EF false).range (-1167386) (-1167385) (10^7) (by decide +kernel)
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_pow] using h

theorem ep_right : 9042530/10^7 ≤ epX true ∧ epX true ≤ 9042531/10^7 := by
  have h := (Bounds.EF true).range 9042530 9042531 (10^7) (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_pow] using h

theorem ep_order : epX false < epX true := by linarith only [ep_left.2,ep_right.1]

theorem K_split (s : ℝ) : K s = Contact.a*(s-epX false)*(epX true-s) := by
  have h₁ := EllipseRef.epX_K false
  have h₂ := EllipseRef.epX_K true
  change K _ = 0 at h₁ h₂
  rw [K_eq] at h₁ h₂ ⊢
  have hid : (epX true-epX false)*(2*Contact.b-Contact.a*(epX true+epX false)) = 0 := by
    linear_combination h₂-h₁
  have h := (mul_eq_zero.mp hid).resolve_left (sub_pos.mpr ep_order).ne'
  linear_combination h₁ + (s-epX false)*h

end
end LowChord
