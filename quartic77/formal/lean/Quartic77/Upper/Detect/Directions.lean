import Quartic77.Upper.Detect.Eval
import Quartic77.Upper.Detect.PeakGap

/-! Control of the angular velocities and of the differential of the raw height off the cut. -/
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

open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
variable {x y F : ℝ}
def clean (x y a b : ℝ) := K x y*Clear.dq x y a b+(Data.nu:ℝ)*Q x y*Clear.dk x y a b
def gu (x y : ℝ) := -2*U x y*(K x y+p/m*Q x y)
def gw (x y : ℝ) := -2*W x y*(K x y+q/m*Q x y)
abbrev αx := Fixed.Aux.alphaX
abbrev αy := Fixed.Aux.alphaY
def au (x y : ℝ) := c*αx x y-e*αy x y
def aw (x y : ℝ) := e*αx x y+c*αy x y

theorem split (x y a b : ℝ) : clean x y a b=gu x y*U a b+gw x y*W a b := by
  rw [clean,gu,gw,nu]
  change K x y*(-2*(U x y*U a b+W x y*W a b))+
    1/m*Q x y*(-2*(p*U x y*U a b+q*W x y*W a b))=_
  ring
theorem Area.split (h : Area x y) (a b : ℝ) : Q x y*K x y*df₀ x y a b = clean x y a b := by
  rw [←h.pristine]
  simp only [Tau.Ry,Tau.step,Bool.false_eq_true,if_false,zero_mul,add_zero]
  rfl

theorem ca : |c| ≤ 1 := by exact_mod_cast Data.c_size
theorem ea : |e| ≤ 1 := by exact_mod_cast Data.e_size
theorem first₀ (x y : ℝ) : clean x y 1 0=gu x y*c+gw x y*e := by
  simp only [split,U,W,Fixed.Aux.U,Fixed.Aux.W,mul_one,mul_zero,sub_zero,add_zero]
theorem second₀ (x y : ℝ) : clean x y 0 1=gu x y*(-e)+gw x y*c := by
  simp only [split,U,W,Fixed.Aux.U,Fixed.Aux.W,mul_one,mul_zero,zero_sub,zero_add]

namespace Spot
variable (h : Spot F x y)
include h
theorem Hb : |Clear.H x y| ≤ 10^3 := by
  have hu := h.disk.H_bound
  have hb : |Q x y*K x y| ≤ 2*60 := h.disk.rot.Qb ⊗ᵦ h.disk.rot.Kb
  change |Clear.H x y-Q x y*K x y| ≤ _ at hu
  linarith only [abs_sub_abs_le_abs_sub (Clear.H x y) (Q x y*K x y),hu,hb,eps_small]
theorem axisX : |αx x y-clean x y 1 0| ≤ dec 80000000 := by
  rw [αx,Clear.CX]
  exact (Clear.approx h.disk diskX).trans (by linarith only [esmall 80000000 4 (by decide)])
variable (hg : clip ≤ |L y|)
include hg
theorem axisY : |αy x y-clean x y 0 1| ≤ dec 80000000 := by
  have hu : |regular x y 0 1-clean x y 0 1| ≤ dec 81000000 :=
    (Clear.approx h.disk diskY).trans (by linarith only [esmall 81000000 4 (by decide)])
  have hz : |eps*Clear.H x y/L y| ≤ dec 81000000 := by
    rw [abs_div,div_le_iff₀ (cp.trans_le hg)]
    refine le_trans ((abs_of_pos eps_pos).le ⊗ᵦ h.Hb)
      (le_trans ?_ (mul_le_mul_of_nonneg_left hg (dec_pos _).le))
    rw [clip,←dec_add,mul_comm]
    exact esmall _ _ (by decide)
  rw [αy,Clear.CY,add_sub_right_comm]
  exact (hu ⊕ᵦ hz).trans (by linarith only [two_dec (by decide : 80000000+1 ≤ 81000000)])

theorem auB : |au x y-gu x y| ≤ dec 79000000 := by
  rw [show au x y-gu x y=c*(αx x y-clean x y 1 0)-e*(αy x y-clean x y 0 1) by
    rw [au,first₀,second₀];linear_combination gu x y*Chart.unit_rotation]
  exact (ca ⊗ᵦ h.axisX ⊖ᵦ ea ⊗ᵦ h.axisY hg).trans (by linarith only [two_dec (by decide : 79000000+1 ≤ 80000000)])

theorem awB : |aw x y-gw x y| ≤ dec 79000000 := by
  rw [show aw x y-gw x y=e*(αx x y-clean x y 1 0)+c*(αy x y-clean x y 0 1) by
    rw [aw,first₀,second₀];linear_combination gw x y*Chart.unit_rotation]
  exact (ea ⊗ᵦ h.axisX ⊕ᵦ ca ⊗ᵦ h.axisY hg).trans (by linarith only [two_dec (by decide : 79000000+1 ≤ 80000000)])

theorem dfB {a b : ℝ} (ha : Fixed.Aux.alpha x y a b=0) :
    |df₀ x y a b| ≤ dec 79000000*(|a|+|b|) := by
  rw [Fixed.Aux.alpha_linear] at ha
  have he : -(Q x y*K x y)*df₀ x y a b=
      (αx x y-clean x y 1 0)*a+(αy x y-clean x y 0 1)*b := by
    rw [neg_mul,h.area.split,first₀,second₀,split]
    unfold U W Fixed.Aux.U Fixed.Aux.W αx αy
    linear_combination -ha
  have hh : dec 37020 ≤ -(Q x y*K x y) := le_neg.mp h.area.base
  apply le_of_mul_le_mul_left _ (dec_pos 37020)
  calc
    _ ≤ -(Q x y*K x y)*|df₀ x y a b| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ ≤ dec 80000000*(|a|+|b|) := by
      rw [←abs_of_pos ((dec_pos _).trans_le hh),←abs_mul,he,mul_add]
      exact h.axisX ⊗ᵦ le_rfl ⊕ᵦ h.axisY hg ⊗ᵦ le_rfl
    _ ≤ _ := by rw [←mul_assoc,←dec_add];exact mul_le_mul_of_nonneg_right (dec_le (by decide)) (by positivity)
end Spot

variable {Γ : Set Plane} (l : ChartLoop Γ)
def 𝒰 (t : ℝ) := U (l.x t) (l.y t)
def 𝒲 (t : ℝ) := W (l.x t) (l.y t)
def 𝒬 (t : ℝ) := Q (l.x t) (l.y t)
theorem du (t : ℝ) : HasDerivAt (𝒰 l) (U (l.V t).1 (l.V t).2) t :=
  ((first_der (l.der t)).const_mul c).sub ((second_der (l.der t)).const_mul e)
theorem dw (t : ℝ) : HasDerivAt (𝒲 l) (W (l.V t).1 (l.V t).2) t :=
  ((first_der (l.der t)).const_mul e).add ((second_der (l.der t)).const_mul c)
theorem dq (t : ℝ) : HasDerivAt (𝒬 l) (Clear.dq (l.x t) (l.y t) (l.V t).1 (l.V t).2) t :=
  Quartic77.Fixed.Dyadic.ChordForm.Q_deriv (du l t) (dw l t)
theorem velocities (t : ℝ) : U (l.V t).1 (l.V t).2= -aw (l.x t) (l.y t)/L (l.y t)^2 ∧
    W (l.V t).1 (l.V t).2=au (l.x t) (l.y t)/L (l.y t)^2 := by
  rw [l.speed]
  let a := αx (l.x t) (l.y t)
  let b := αy (l.x t) (l.y t)
  let z := L (l.y t)^2
  change c*(1/z* -b)-e*(1/z*a)= -(e*a+c*b)/z ∧ e*(1/z* -b)+c*(1/z*a)=(c*a-e*b)/z
  constructor <;> ring
end Detect

end
end Quartic77.Upper
