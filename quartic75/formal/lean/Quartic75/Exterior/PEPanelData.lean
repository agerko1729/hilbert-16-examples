import Quartic75.Exterior.PENumerator
import Quartic75.Exterior.PEMass
import Quartic75.Center.WCDensityBase

/-!
# Residual conditions for the two early peak tests

Each curve uses a global parameter on [0,1]. A polynomial panel
uses local parameter u in [-1,1] and the affine map to its own
subinterval. Its moments include the local Jacobian.
-/
namespace PeakEarly.Verify
open Quartic75 Set
noncomputable section
set_option autoImplicit false
export WideChord (X_mem)
export MidChord (X X_der X_left X_right)

inductive Kind where
  | low | patch | jump | base | ratio | top | wall
  deriving DecidableEq, Repr

structure Curve where
  kind : Kind
  lo : ℝ
  hi : ℝ
  start : ℝ

def lowC (F a0 : ℝ) : Curve := ⟨.low,a0,Z F,q*(1-a0)-1⟩
def patchC (F : ℝ) : Curve := ⟨.patch,Z F,Ym,-K (l F)⟩
def jumpC : Curve := ⟨.jump,Yp,3*Yp/4,1⟩
def baseC (F : ℝ) : Curve := ⟨.base,Z F,3*Z F/4,1⟩
def ratioC (F : ℝ) : Curve := ⟨.ratio,Yp,Z F,1⟩
def topC : Curve := ⟨.top,0,-wallU (epX false),1⟩
def wallC (F : ℝ) : Curve := ⟨.wall,l F,epX false,1⟩

namespace Curve
def gap (g : Curve) := g.hi-g.lo
def line (g : Curve) (s : ℝ) := g.lo+g.gap*s
def z (g : Curve) (s : ℝ) : ℝ :=
  match g.kind with
  | .low => g.lo+g.gap*s^2
  | .top | .wall => 1
  | _ => g.line s
def dz (g : Curve) (s : ℝ) : ℝ :=
  match g.kind with
  | .low => 2*g.gap*s
  | .top | .wall => 0
  | _ => g.gap
def rise (g : Curve) : Bool :=
  match g.kind with
  | .low | .patch => true
  | _ => false
def m (g : Curve) := if g.rise then Chart.m else -Chart.m
def phase (g : Curve) (s : ℝ) := g.start*(g.z 0/g.z s)^g.m
def ordered (g : Curve) : Prop :=
  match g.kind with
  | .low | .patch => 1/20 ≤ g.lo ∧ g.lo ≤ g.hi
  | .top | .wall => True
  | _ => 1/20 ≤ g.hi ∧ g.hi ≤ g.lo
end Curve

def tol : ℝ := 1/10^105
def jtol : ℝ := 1/10^110

structure Roots (z e b : ℝ) : Prop where
  ep : 0 ≤ e
  bp : 0 ≤ b
  eu : |delta*e^2-(q*(1-z)-1)| ≤ tol
  ew : |delta*b^2-(1-p+p*z)| ≤ tol

structure Turn (s z h j v f : ℝ) : Prop where
  vp : 0 ≤ v
  u : |delta*s^2*v^2-(q*(1-z)-1)+j| ≤ tol
  val : |z^2*j*f-4*h*s^2*v*H₂ z| ≤ tol
  bound : |f| ≤ 10^6

structure Patch (z h j e b u w f g : ℝ) : Prop where
  roots : Roots z e b
  up : 0 ≤ u
  wp : 0 ≤ w
  eu : |delta*u^2-(q*(1-z)-1)+j| ≤ tol
  ew : |delta*w^2-(1-p+p*z)-j| ≤ tol
  uf : |delta*z^2*(e+u)*f-h*H₂ z| ≤ tol
  wg : |delta*z^2*(b+w)*g-h*H₁ z| ≤ tol
  fb : |f| ≤ 10^6
  gb : |g| ≤ 10^6

def parts (b : Bool) (z e w : ℝ) := if b then H₂ z*e-H₁ z*w else H₂ z*e+H₁ z*w
structure Ellipse (jump : Bool) (z h j e b f : ℝ) : Prop where
  roots : Roots z e b
  res : |z^2*f+h*j*parts jump z e b| ≤ tol

def Rule (g : Curve) (s d j f : ℝ) : Prop :=
  let z := g.z s
  let h := d*g.gap
  match g.kind with
  | .low => ∃ v, Turn s z h j v f
  | .patch => ∃ e b u w f₁ f₂, Patch z h j e b u w f₁ f₂ ∧ f=f₂-f₁
  | .jump => ∃ e b, Ellipse true z h j e b f
  | .base => ∃ e b, Ellipse false z h j e b f
  | .ratio => True
  | .top => |q*(EllipseRef.zu (g.hi*s))^2*f+2*h*H₂ (EllipseRef.zu (g.hi*s))| ≤ tol
  | .wall => |Dreg (g.line s)*f-h*Nreg (g.line s)| ≤ tol

local notation "I" => Icc (-1:ℝ) 1
structure Panel (g : Curve) (a b ji jf : ℝ) (pj pr : ℝ → ℝ) : Prop where
  le : a ≤ b
  dj : Differentiable ℝ pj
  cr : Continuous pr
  ini : |pj (-1)-ji| ≤ jtol
  term : |pj 1-jf| ≤ jtol
  ode : ∀ u ∈ I, |g.z (X a b u)*deriv pj u+g.m*g.dz (X a b u)*WideChord.d a b*pj u| ≤ jtol
  res : ∀ u ∈ I, Rule g (X a b u) (WideChord.d a b) (pj u) (pr u)

inductive Panels (g : Curve) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | one {a b ji jf : ℝ} {pj pr : ℝ → ℝ} (p : Panel g a b ji jf pj pr) :
      Panels g 1 a b ji jf (∫ u in (-1:ℝ)..1, pr u)
  | add {n m : ℕ} {a b c ji jc jf v w : ℝ}
      (p : Panels g n a c ji jc v) (q : Panels g m c b jc jf w) :
      Panels g (n+m) a b ji jf (v+w)

def Sum (g : Curve) (jf v : ℝ) :=
  ∃ n ≤ 500, ∃ ji, |ji-g.start| ≤ jtol ∧ Panels g n 0 1 ji jf v

def Estimate (g : Curve) (f : ℝ → ℝ) (e : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ d ∈ Icc (0:ℝ) 1, ∀ j v : ℝ,
    |j-g.phase s| ≤ tol → Rule g s d j v → |v-d*f s| ≤ e

end
end PeakEarly.Verify
