import Quartic75.FieldAlgebra
import Quartic75.FieldConstants

/-!
# The two quartic components

Each block is a homogeneous polynomial in three variables X, L, Z.
The physical sections are evaluated at (X, 1, Z). For Z ≠ 0 these
are Z⁴ times the corresponding sections at (X/Z, 1/Z, 1).
D denotes differentiation in the direction (x, L) in the auxiliary
plane, with the coefficient rehomogenized to the indicated degree.
-/
namespace Quartic75
noncomputable section
namespace Form

def neg (A : Form n) := scale (-1) A
def sub (A B : Form n) := add A (neg B)
scoped infixl:65 " ⊞ " => Form.add
scoped infixl:65 " ⊟ " => Form.sub
scoped infixl:70 " ⊠ " => Form.mul
scoped infixr:73 " •ₕ " => Form.scale

end Form

namespace Model
open Data Form

def Z2 : Form 2 := z ⊠ z
def Z3 : Form 3 := Z2 ⊠ z
def Z4 : Form 4 := Z2 ⊠ Z2
def X2 : Form 2 := x ⊠ x
def X3 : Form 3 := X2 ⊠ x
def X4 : Form 4 := X2 ⊠ X2

def U : Form 1 := c •ₕ x ⊟ e •ₕ (l ⊟ d •ₕ z)
def W : Form 1 := e •ₕ x ⊞ c •ₕ (l ⊟ d •ₕ z)
def Q : Form 2 := Z2 ⊟ U ⊠ U ⊟ W ⊠ W
def K : Form 2 := Z2 ⊟ p •ₕ (U ⊠ U) ⊟ q •ₕ (W ⊠ W)
def shift : Form 1 := uU •ₕ U ⊞ uW •ₕ W

def DU : Form 1 := c •ₕ x ⊟ e •ₕ l
def DW : Form 1 := e •ₕ x ⊞ c •ₕ l
def DQ : Form 2 := (-2) •ₕ (U ⊠ DU ⊞ W ⊠ DW)
def DK : Form 2 := (-2) •ₕ (p •ₕ (U ⊠ DU) ⊞ q •ₕ (W ⊠ DW))
def DShift : Form 1 := uU •ₕ DU ⊞ uW •ₕ DW

def Qx : Form 1 := (-2) •ₕ (c •ₕ U ⊞ e •ₕ W)
def Kx : Form 1 := (-2) •ₕ (c •ₕ p •ₕ U ⊞ e •ₕ q •ₕ W)
def shiftX : ℚ := c*uU + e*uW

def A1 : Form 2 := a0 •ₕ Z2 ⊞ a1 •ₕ Q
def A2 : Form 2 := a3 •ₕ Z2 ⊞ a4 •ₕ Q
def B : Form 1 := a2 •ₕ W ⊟ a5 •ₕ U

/-- The degree-five terms cancel before homogenization. -/
def omegaD : Form 4 :=
  z ⊠ (A1 ⊠ DW ⊟ A2 ⊠ DU) ⊞
  Q ⊠ B ⊠ (z ⊟ d •ₕ (e •ₕ U ⊟ c •ₕ W)) ⊞
  (d*(c*a2+e*a5)) •ₕ (Q ⊠ Q) ⊟ g •ₕ (Z2 ⊠ DK)

def omegaX : Form 4 :=
  Z2 ⊠ (e •ₕ A1 ⊟ c •ₕ A2) ⊞ (e*a2-c*a5) •ₕ (Q ⊠ Q) ⊟
  (1/2) •ₕ (Q ⊠ B ⊠ Qx) ⊟ g •ₕ (Z3 ⊠ Kx)

def R : Form 3 := W ⊠ (r0 •ₕ Z2 ⊞ r1 •ₕ Q ⊞ r2 •ₕ K)
def S : Form 3 := U ⊠ (s0 •ₕ Z2 ⊞ s1 •ₕ Q ⊞ s2 •ₕ K)
def correctionD : Form 4 := R ⊠ DU ⊞ S ⊠ DW
def correctionX : Form 3 := c •ₕ R ⊞ e •ₕ S

/-- Homogeneous expression for x b(x) + T(x). -/
def residual : Form 4 := t0 •ₕ Z4 ⊞ t1 •ₕ (x ⊠ Z3) ⊞ t3 •ₕ (X3 ⊠ z)

def P0 : Form 4 := neg (K ⊠ DQ) ⊟ nu •ₕ (Q ⊠ DK)
def P1 : Form 4 :=
  neg (z ⊠ shift ⊠ DQ) ⊟ nu •ₕ (z ⊠ Q ⊠ DShift) ⊟ Q ⊠ K ⊞ gamma •ₕ omegaD
def P2 : Form 4 :=
  neg (z ⊠ Q ⊠ shift) ⊞ gamma •ₕ (correctionD ⊞ residual)

def H0 : Form 4 := neg (z ⊠ (K ⊠ Qx ⊞ nu •ₕ (Q ⊠ Kx)))
def H1 : Form 4 :=
  neg (Z2 ⊠ (shift ⊠ Qx ⊞ nu •ₕ shiftX •ₕ Q)) ⊞ gamma •ₕ omegaX
def H2 : Form 4 := gamma •ₕ (z ⊠ correctionX ⊟ t5 •ₕ X4)

/-- A quadratic in the perturbation parameter. -/
def assemble (A B C : Form 4) : Form 4 := A ⊞ eps •ₕ B ⊞ (eps^2) •ₕ C
def P : Form 4 := assemble P0 P1 P2
def H : Form 4 := assemble H0 H1 H2

end Model

def polyX : Poly := Model.P.poly
def polyZ : Poly := Model.H.poly

/-- Autonomous polynomial vector field on the real plane. -/
def field (w : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval₂ (Rat.castHom ℝ) ![w.1,w.2] polyX,
   MvPolynomial.eval₂ (Rat.castHom ℝ) ![w.1,w.2] polyZ)

theorem field_eval (X Z : ℝ) :
    field (X,Z) = (Model.P.value X 1 Z, Model.H.value X 1 Z) := by
  rw [field, polyX, polyZ, Form.eval, Form.eval]

theorem degree_le_four : polyX.totalDegree ≤ 4 ∧ polyZ.totalDegree ≤ 4 :=
  ⟨Model.P.degree, Model.H.degree⟩

end
end Quartic75
