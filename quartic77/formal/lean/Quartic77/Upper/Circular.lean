import Quartic77.Upper.Outward
import Quartic77.Upper.Disk

/-! The angular coefficient on a circle separates into a small regular term and the wall term. -/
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

def regular (x y a b : ℝ) :=
  Chart.Kstar x y*Fixed.Aux.dQ (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b) +
    ν * Chart.Q x y * Fixed.Aux.dKstar (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b) -
    sigma*rho x y a b

theorem regular_split (x y a b : ℝ) :
    Fixed.Aux.alpha x y a b = regular x y a b + eps*(b/Fixed.Aux.L y)*Fixed.Aux.thetaDen x y := by
  unfold Fixed.Aux.alpha regular rho Chart.Kstar Chart.Q Fixed.Aux.thetaDen Cap77.sigma Cap77.eps
  ring

theorem Disk.turn_bound (h : Disk x y) : |regular x y (-y) x| ≤ 8/100 := by
  have hd : Fixed.Aux.dQ (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U (-y) x) (Fixed.Aux.W (-y) x) = 0 := by
    rw [Fixed.Aux.dQ,dot];ring
  rw [regular,hd,mul_zero,zero_add]
  exact (nu_abs ⊗ᵦ h.rot.Qb ⊗ᵦ h.rot.dks h.normal.rot ⊖ᵦ sig_abs ⊗ᵦ h.rhob h.normal).trans (by norm_num)

theorem K_upper (x y : ℝ) : Chart.K x y ≤ 1-101/100*(x^2+y^2) := by
  have u := mul_le_mul_of_nonneg_right Chart.p_bounds.1.le (sq_nonneg (Fixed.Aux.U x y))
  have v := mul_le_mul_of_nonneg_right Chart.q_bounds.1.le (sq_nonneg (Fixed.Aux.W x y))
  unfold Chart.K Fixed.Aux.K
  linarith only [u,v,rotation x y,sq_nonneg (Fixed.Aux.W x y)]

theorem Disk.shift_bound (h : Disk x y) : |Chart.Kstar x y-Chart.K x y| ≤ 400*eps := by
  change |(Chart.K x y + eps*_)-Chart.K x y| ≤ _
  rw [add_sub_cancel_left, abs_mul,abs_of_pos eps_pos,mul_comm]
  exact mul_le_mul_of_nonneg_right h.rot.sb eps_pos.le

theorem Disk.H_bound (h : Disk x y) :
    |Fixed.Aux.thetaDen x y-Chart.Q x y*Chart.K x y| ≤ 1100*eps := by
  have hs : |sigma| ≤ eps := by rw [abs_of_pos sigma_pos]; exact sigma_le
  have k1 : |Chart.Q x y| ≤ 2 := h.rot.Qb
  have hu := k1 ⊗ᵦ h.shift_bound ⊖ᵦ hs ⊗ᵦ h.Tb
  have hi : Fixed.Aux.thetaDen x y-Chart.Q x y*Chart.K x y =
      Chart.Q x y*(Chart.Kstar x y-Chart.K x y)-sigma*Fixed.Aux.T x := by
    unfold Fixed.Aux.thetaDen Chart.Q Chart.Kstar Cap77.sigma
    ring
  rw [hi]; linarith only [hu]

theorem Disk.H_pos (h : Disk x y) (hr : 2 ≤ x^2+y^2) : 0 < Fixed.Aux.thetaDen x y := by
  have ha : (1:ℝ) ≤ -Chart.Q x y := by rw [Chart.Q_formula]; linarith only [hr]
  have hb : (1:ℝ) ≤ -Chart.K x y := by linarith only [K_upper x y,hr]
  have t := mul_le_mul ha hb (by norm_num) (by linarith only [ha])
  linarith only [t,(abs_le.mp h.H_bound).1,eps_small]

theorem Disk.span (h : Disk x y) {s : ℝ} (hs : s^2 = 1) : (Fixed.Aux.L y+s*x)^2 ≤ 10 := by
  have v : d*y ≤ 6/10 := by
    have pd : |d| ≤ 3/10 := by rw [abs_le];constructor <;> linarith only [Chart.d_bounds.1,Chart.d_bounds.2]
    linarith only [(abs_le.mp (prod pd h.right)).2]
  have u : d^2 ≤ 1/10 := by nlinarith only [Chart.d_bounds.1,Chart.d_bounds.2]
  have i : (s*x)^2 = x^2 := by rw [mul_pow,hs,one_mul]
  unfold Disk at h
  unfold Fixed.Aux.L
  nlinarith only [i,h,u,v,sq_nonneg (y+d-s*x)]

theorem Disk.turn_lower (h : Disk x y) {s : ℝ} (hs : s^2=1)
    (hr : 2 ≤ x^2+y^2) (hu : 0 ≤ s*(x/Fixed.Aux.L y)) :
    -8/100 ≤ s*(x*Fixed.Aux.alphaY x y-y*Fixed.Aux.alphaX x y) := by
  have hv := Fixed.Aux.alpha_linear x y (-y) x
  rw [show x*Fixed.Aux.alphaY x y-y*Fixed.Aux.alphaX x y=Fixed.Aux.alpha x y (-y) x by linarith only [hv], regular_split]
  have sl : |s| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hs]
  have a := mul_nonneg (mul_nonneg eps_pos.le hu) (h.H_pos hr).le
  linarith only [a, (abs_le.mp (sl ⊗ᵦ h.turn_bound)).1]

end
end Quartic77.Upper
