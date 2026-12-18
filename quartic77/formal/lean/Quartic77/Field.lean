import Quartic77.Algebra
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The two quartic components

Each block is a homogeneous polynomial in three variables X, L, Z.
The physical sections are evaluated at (X, 1, Z). For Z ≠ 0 these
are Z⁴ times the corresponding sections at (X/Z, 1/Z, 1).
D denotes differentiation in the direction (x, L) in the auxiliary
plane, with the coefficient rehomogenized to the indicated degree.
-/
namespace Quartic77
open Quartic75
noncomputable section
namespace Model

def neg (A : Form n) := Form.scale (-1) A
def sub (A B : Form n) := Form.add A (neg B)
scoped infixl:65 " ⊞ " => Form.add
scoped infixl:65 " ⊟ " => Model.sub
scoped infixl:70 " ⊠ " => Form.mul
scoped infixr:73 " •ₕ " => Form.scale

open Form

def Z2 : Form 2 := z ⊠ z
def Z3 : Form 3 := Z2 ⊠ z
def Z4 : Form 4 := Z2 ⊠ Z2
def X2 : Form 2 := x ⊠ x
def X3 : Form 3 := X2 ⊠ x
def X4 : Form 4 := X2 ⊠ X2

variable (cfg : Params)

def U : Form 1 := cfg.c •ₕ x ⊟ cfg.e •ₕ (l ⊟ cfg.d •ₕ z)
def W : Form 1 := cfg.e •ₕ x ⊞ cfg.c •ₕ (l ⊟ cfg.d •ₕ z)
def Q : Form 2 := Z2 ⊟ U cfg ⊠ U cfg ⊟ W cfg ⊠ W cfg
def K : Form 2 := Z2 ⊟ cfg.p •ₕ (U cfg ⊠ U cfg) ⊟ cfg.q •ₕ (W cfg ⊠ W cfg)
def shift : Form 1 := cfg.y5 •ₕ U cfg ⊞ cfg.y6 •ₕ W cfg

def DU : Form 1 := cfg.c •ₕ x ⊟ cfg.e •ₕ l
def DW : Form 1 := cfg.e •ₕ x ⊞ cfg.c •ₕ l
def DQ : Form 2 := (-2) •ₕ (U cfg ⊠ DU cfg ⊞ W cfg ⊠ DW cfg)
def DK : Form 2 := (-2) •ₕ (cfg.p •ₕ (U cfg ⊠ DU cfg) ⊞ cfg.q •ₕ (W cfg ⊠ DW cfg))
def DShift : Form 1 := cfg.y5 •ₕ DU cfg ⊞ cfg.y6 •ₕ DW cfg

def Qx : Form 1 := (-2) •ₕ (cfg.c •ₕ U cfg ⊞ cfg.e •ₕ W cfg)
def Kx : Form 1 := (-2) •ₕ (cfg.c •ₕ cfg.p •ₕ U cfg ⊞ cfg.e •ₕ cfg.q •ₕ W cfg)
def shiftX : ℚ := cfg.c*cfg.y5 + cfg.e*cfg.y6

def A1 : Form 2 := cfg.a0 •ₕ Z2 ⊞ cfg.a1 •ₕ Q cfg
def A2 : Form 2 := cfg.a3 •ₕ Z2 ⊞ cfg.a4 •ₕ Q cfg
def B : Form 1 := cfg.a2 •ₕ W cfg ⊟ cfg.a5 •ₕ U cfg

/-- The degree-five terms cancel before homogenization. -/
def omegaD : Form 4 :=
  z ⊠ (A1 cfg ⊠ DW cfg ⊟ A2 cfg ⊠ DU cfg) ⊞
  Q cfg ⊠ B cfg ⊠ (z ⊟ cfg.d •ₕ (cfg.e •ₕ U cfg ⊟ cfg.c •ₕ W cfg)) ⊞
  (cfg.d*(cfg.c*cfg.a2+cfg.e*cfg.a5)) •ₕ (Q cfg ⊠ Q cfg) ⊟ cfg.g •ₕ (Z2 ⊠ DK cfg)

def omegaX : Form 4 :=
  Z2 ⊠ (cfg.e •ₕ A1 cfg ⊟ cfg.c •ₕ A2 cfg) ⊞ (cfg.e*cfg.a2-cfg.c*cfg.a5) •ₕ (Q cfg ⊠ Q cfg) ⊟
  (1/2) •ₕ (Q cfg ⊠ B cfg ⊠ Qx cfg) ⊟ cfg.g •ₕ (Z3 ⊠ Kx cfg)

def chi : Form 2 := cfg.y1 •ₕ K cfg ⊞ cfg.y2 •ₕ Z2 ⊞ cfg.y3 •ₕ (Z2 ⊟ Q cfg)
def R : Form 3 := neg (W cfg ⊠ chi cfg)
def S : Form 3 := U cfg ⊠ (chi cfg ⊞ cfg.y4 •ₕ Z2)
def correctionD : Form 4 := R cfg ⊠ DU cfg ⊞ S cfg ⊠ DW cfg
def correctionX : Form 3 := cfg.c •ₕ R cfg ⊞ cfg.e •ₕ S cfg

/-- Homogeneous expression for x b(x) + T(x). -/
def residual : Form 4 := cfg.t0 •ₕ Z4 ⊞ cfg.t1 •ₕ (x ⊠ Z3) ⊞ cfg.t3 •ₕ (X3 ⊠ z)

def P0 : Form 4 := neg (K cfg ⊠ DQ cfg) ⊟ cfg.nu •ₕ (Q cfg ⊠ DK cfg)
def P1 : Form 4 :=
  neg (z ⊠ shift cfg ⊠ DQ cfg) ⊟ cfg.nu •ₕ (z ⊠ Q cfg ⊠ DShift cfg) ⊟ Q cfg ⊠ K cfg ⊞ cfg.gamma •ₕ omegaD cfg
def P2 : Form 4 :=
  neg (z ⊠ Q cfg ⊠ shift cfg) ⊞ cfg.gamma •ₕ (correctionD cfg ⊞ residual cfg)

def H0 : Form 4 := neg (z ⊠ (K cfg ⊠ Qx cfg ⊞ cfg.nu •ₕ (Q cfg ⊠ Kx cfg)))
def H1 : Form 4 :=
  neg (Z2 ⊠ (shift cfg ⊠ Qx cfg ⊞ cfg.nu •ₕ shiftX cfg •ₕ Q cfg)) ⊞ cfg.gamma •ₕ omegaX cfg
def H2 : Form 4 := cfg.gamma •ₕ (z ⊠ correctionX cfg ⊟ cfg.t5 •ₕ X4)

/-- A quadratic in the perturbation parameter. -/
def assemble (A B C : Form 4) : Form 4 := A ⊞ cfg.eps •ₕ B ⊞ (cfg.eps^2) •ₕ C
def P : Form 4 := assemble cfg (P0 cfg) (P1 cfg) (P2 cfg)
def H : Form 4 := assemble cfg (H0 cfg) (H1 cfg) (H2 cfg)

end Model

variable (cfg : Params)

def polyX : Poly := (Model.P cfg).poly
def polyZ : Poly := (Model.H cfg).poly

/-- Autonomous polynomial vector field on the real plane. -/
def field (w : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval₂ (Rat.castHom ℝ) ![w.1,w.2] (polyX cfg),
   MvPolynomial.eval₂ (Rat.castHom ℝ) ![w.1,w.2] (polyZ cfg))

theorem field_eval (X Z : ℝ) :
    field cfg (X,Z) = ((Model.P cfg).value X 1 Z, (Model.H cfg).value X 1 Z) := by
  rw [field, polyX, polyZ, Form.eval, Form.eval]

theorem degree_le_four : (polyX cfg).totalDegree ≤ 4 ∧ (polyZ cfg).totalDegree ≤ 4 :=
  ⟨(Model.P cfg).degree, (Model.H cfg).degree⟩

private theorem form_smooth (a : Form n) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun w : ℝ × ℝ => a.value w.1 1 w.2) := by
  induction a with
  | x => exact contDiff_fst
  | l => exact contDiff_const
  | z => exact contDiff_snd
  | scale c a h => exact contDiff_const.mul h
  | add a b h l => exact h.add l
  | mul a b h l => exact h.mul l

theorem field_contDiff (k : WithTop ℕ∞) : ContDiff ℝ k (field cfg) := by
  have h : field cfg = fun w : ℝ × ℝ =>
      ((Model.P cfg).value w.1 1 w.2, (Model.H cfg).value w.1 1 w.2) :=
    funext fun w => field_eval cfg w.1 w.2
  rw [h]
  exact (form_smooth (Model.P cfg) k).prodMk (form_smooth (Model.H cfg) k)

theorem field_lipschitz : LocallyLipschitz (field cfg) := (field_contDiff cfg 1).locallyLipschitz

namespace Aux

def U (x y : ℝ) : ℝ := cfg.c*x - cfg.e*y
def W (x y : ℝ) : ℝ := cfg.e*x + cfg.c*y
def L (y : ℝ) : ℝ := y + cfg.d
def Q (u w : ℝ) : ℝ := 1 - u^2 - w^2
def K (u w : ℝ) : ℝ := 1 - cfg.p*u^2 - cfg.q*w^2
def shift (u w : ℝ) : ℝ := cfg.y5*u + cfg.y6*w
def Kstar (u w : ℝ) : ℝ := K cfg u w + cfg.eps*shift cfg u w

def dQ (u w i j : ℝ) : ℝ := -2*(u*i + w*j)
def dK (u w i j : ℝ) : ℝ := -2*(cfg.p*u*i + cfg.q*w*j)
def dKstar (u w i j : ℝ) : ℝ := dK cfg u w i j + cfg.eps*shift cfg i j

def A1 (z : ℝ) : ℝ := cfg.a0 + cfg.a1*z + cfg.a2*z^2
def A2 (z : ℝ) : ℝ := cfg.a3 + cfg.a4*z + cfg.a5*z^2

def omega (u w i j : ℝ) : ℝ :=
  A1 cfg (Q u w)*j - A2 cfg (Q u w)*i - (1/2)*Q u w*(cfg.a2*w-cfg.a5*u)*dQ u w i j - cfg.g*dK cfg u w i j

def chi (u w : ℝ) : ℝ := cfg.y1*K cfg u w + cfg.y2 + cfg.y3*(1-Q u w)

def correction (u w i j : ℝ) : ℝ := chi cfg u w*(u*j-w*i) + cfg.y4*u*j

def omegaStar (u w i j : ℝ) : ℝ := omega cfg u w i j + cfg.eps*correction cfg u w i j

def T (x : ℝ) : ℝ := cfg.t0 + cfg.t1*x + cfg.t3*x^3 + cfg.t5*x^5
def b (x : ℝ) : ℝ := -(cfg.t5:ℝ)*x^4
def sigma : ℝ := (cfg.eps:ℝ)*(cfg.gamma:ℝ)

/-- Value of α at (x,y) in the direction (dx,dy). -/
def alpha (x y dx dy : ℝ) : ℝ :=
  let u := U cfg x y
  let w := W cfg x y
  let i := U cfg dx dy
  let j := W cfg dx dy
  Kstar cfg u w*dQ u w i j + cfg.nu*Q u w*dKstar cfg u w i j + cfg.eps*Q u w*Kstar cfg u w*(dy/L cfg y)
    - sigma cfg*(omegaStar cfg u w i j + cfg.eps*b cfg x*dx + cfg.eps*T cfg x*(dy/L cfg y))

def alphaX (x y : ℝ) : ℝ := alpha cfg x y 1 0
def alphaY (x y : ℝ) : ℝ := alpha cfg x y 0 1

theorem alpha_linear (x y a h : ℝ) :
    alpha cfg x y a h = a*alphaX cfg x y + h*alphaY cfg x y := by
  unfold alphaX alphaY alpha
  generalize U cfg x y = u, W cfg x y = w
  simp only [U, W, dKstar, omegaStar, correction, omega, dQ, dK, shift]
  ring

end Aux
end
end Quartic77
