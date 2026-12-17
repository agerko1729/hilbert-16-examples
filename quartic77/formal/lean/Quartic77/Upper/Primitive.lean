import Quartic77.Upper.AxesRef
import Quartic77.Upper.Period

/-! An extension of the ellipse primitive including its normal derivative. -/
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

abbrev U := Fixed.Aux.U
abbrev V := Fixed.Aux.W
def liftU (u : ℝ) := ∫ t in (0:ℝ)..u, vU (zu t)
def liftW (w : ℝ) := ∫ t in (0:ℝ)..w, vW (zw t)
def prim (x y : ℝ) :=
  liftW (V x y) - liftU (U x y) - K x y*M (Q x y) (U x y) (V x y) - ν*(Q x y^2788*Fixed.Aux.T x)
def wallT (x y a b : ℝ) := ν*(2788*(Q x y)^2787*dq x y a b*Fixed.Aux.T x + (Q x y)^2788*(tp x*a))
def grad (x y a b : ℝ) :=
  vW (zw (V x y))*V a b - vU (zu (U x y))*U a b -
    (Clear.dk x y a b*M (Q x y) (U x y) (V x y) +
      K x y*dM (Q x y) (U x y) (V x y) (dq x y a b) (U a b) (V a b)) - wallT x y a b
def bare (x y a b : ℝ) := (Q x y)^2788*Fixed.Aux.omega (U x y) (V x y) (U a b) (V a b) - wallT x y a b

theorem liftU_d (u : ℝ) : HasDerivAt liftU (vU (zu u)) u := by
  have h : Continuous (fun t => vU (zu t)) := by unfold vU value zu;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
theorem liftW_d (w : ℝ) : HasDerivAt liftW (vW (zw w)) w := by
  have h : Continuous (fun t => vW (zw t)) := by unfold vW value zw;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

variable {X Y : ℝ → ℝ} {t : ℝ}
theorem differential (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun r => prim (X r) (Y r)) (grad (X t) (Y t) i j) t := by
  have hu := du hx hy
  have hv := dw hx hy
  have hq := Q_der hx hy
  have hk := K_der hx hy
  have hn := (((hv.const_mul a₂).div_const p).sub ((hu.const_mul a₅).div_const q)).div_const 2
  have hr := (hq.pow 2788).mul ((hq.mul hn).const_add (Data.g:ℝ))
  have hs := (((liftW_d _).comp t hv).sub ((liftU_d _).comp t hu)).sub (hk.mul hr)
  have hd := hs.sub (((hq.pow 2788).mul (T_der hx)).const_mul ν)
  apply hd.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub]
  rfl

theorem grad_linear (x y a b : ℝ) : grad x y a b = a*grad x y 1 0 + b*grad x y 0 1 := by
  unfold grad wallT dM normal
  simp only [dq_eq,dk_eq]
  generalize U x y=u, V x y=w, Q x y^2787=t, Q x y^2788=t'
  unfold U V Fixed.Aux.U Fixed.Aux.W
  ring

theorem grad_eq (x y a b : ℝ) : bare x y a b-grad x y a b =
    (vW (Q x y)-vW (zw (V x y)))*V a b - (vU (Q x y)-vU (zu (U x y)))*U a b +
    K x y*(Q x y^2788 * Q x y*(a₂*V a b/p-a₅*U a b/q) +
      dM (Q x y) (U x y) (V x y) (dq x y a b) (U a b) (V a b)) := by
  have he := strip_eq (U x y) (V x y) (U a b) (V a b)
  change Q x y^2788*_=vW (Q x y)*_-vU (Q x y)*_-M (Q x y) _ _*Clear.dk x y a b+
    Q x y^2788*Q x y*K x y*_ at he
  unfold bare grad
  rw [he]
  ring

theorem bare_eq (x y a b : ℝ) :
    Q x y^2787*rem x y a b-bare x y a b =
      Q x y^2788*eps*(Fixed.Aux.correction (U x y) (V x y) (U a b) (V a b)+Fixed.Aux.b x*a) := by
  unfold rem bare wallT rho Fixed.Aux.omegaStar U V Cap77.eps
  rw [nu_real,show Q x y^2788=Q x y^2787*Q x y from pow_succ _ _]
  generalize Q x y^2787=t
  ring

end Ell

end
end Quartic77.Upper
