import Quartic75.FieldModel

/-!
# The auxiliary one-form

Directions in the rotated plane are denoted by i and j.
The centered K enters ω and the correction. Only the integrable
part of α uses the shifted conic.
-/
namespace Quartic75.Aux
noncomputable section
open Data

def U (x y : ℝ) : ℝ := c*x - e*y
def W (x y : ℝ) : ℝ := e*x + c*y
def L (y : ℝ) : ℝ := y + d
def Q (u w : ℝ) : ℝ := 1 - u^2 - w^2
def K (u w : ℝ) : ℝ := 1 - p*u^2 - q*w^2
def shift (u w : ℝ) : ℝ := uU*u + uW*w
def Kstar (u w : ℝ) : ℝ := K u w + eps*shift u w

def dQ (u w i j : ℝ) : ℝ := -2*(u*i + w*j)
def dK (u w i j : ℝ) : ℝ := -2*(p*u*i + q*w*j)
def dKstar (u w i j : ℝ) : ℝ := dK u w i j + eps*shift i j

def A1 (z : ℝ) : ℝ := a0 + a1*z + a2*z^2
def A2 (z : ℝ) : ℝ := a3 + a4*z + a5*z^2

def omega (u w i j : ℝ) : ℝ :=
  A1 (Q u w)*j - A2 (Q u w)*i - (1/2)*Q u w*(a2*w-a5*u)*dQ u w i j - g*dK u w i j

def correction (u w i j : ℝ) : ℝ :=
  w*(r0+r1*Q u w+r2*K u w)*i + u*(s0+s1*Q u w+s2*K u w)*j

def omegaStar (u w i j : ℝ) : ℝ := omega u w i j + eps*correction u w i j

def T (x : ℝ) : ℝ := t0 + t1*x + t3*x^3 + t5*x^5
def b (x : ℝ) : ℝ := -(t5:ℝ)*x^4
def sigma : ℝ := (eps:ℝ)*(gamma:ℝ)

/-- Value of α at (x,y) in the direction (dx,dy). -/
def alpha (x y dx dy : ℝ) : ℝ :=
  let u := U x y
  let w := W x y
  let i := U dx dy
  let j := W dx dy
  Kstar u w*dQ u w i j + nu*Q u w*dKstar u w i j + eps*Q u w*Kstar u w*(dy/L y)
    - sigma*(omegaStar u w i j + eps*b x*dx + eps*T x*(dy/L y))

def alphaX (x y : ℝ) : ℝ := alpha x y 1 0
def alphaY (x y : ℝ) : ℝ := alpha x y 0 1

theorem alpha_linear (x y a h : ℝ) :
    alpha x y a h = a*alphaX x y + h*alphaY x y := by
  unfold alphaX alphaY alpha
  generalize U x y = u, W x y = w
  simp only [U, W, dKstar, omegaStar, correction, omega, dQ, dK, shift]
  ring

end
end Quartic75.Aux
