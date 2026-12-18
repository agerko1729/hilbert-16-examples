import Quartic77.Early.Boxes

/- Adapted from Quartic75.Exterior PEPanelData, PEInput, PEPoly, PEModel, PEModelFit, PEValidBase, PEValid, PECollect. -/


/-!
# Residual conditions for the three early peak tests

Each curve uses a global parameter on [0,1]. A polynomial panel
uses local parameter u in [-1,1] and the affine map to its own
subinterval. Its moments include the local Jacobian.
-/
namespace Early77.Verify
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
export Wide77 (X_mem)
export Mid77 (X X_der X_left X_right)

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
  | .top => |q*(EllipseRef77.zu (g.hi*s))^2*f+2*h*H₂ (EllipseRef77.zu (g.hi*s))| ≤ tol
  | .wall => |Dreg (g.line s)*f-h*Nreg (g.line s)| ≤ tol

local notation "I" => Icc (-1:ℝ) 1
structure Panel (g : Curve) (a b ji jf : ℝ) (pj pr : ℝ → ℝ) : Prop where
  le : a ≤ b
  dj : Differentiable ℝ pj
  cr : Continuous pr
  ini : |pj (-1)-ji| ≤ jtol
  term : |pj 1-jf| ≤ jtol
  ode : ∀ u ∈ I, |g.z (X a b u)*deriv pj u+g.m*g.dz (X a b u)*Wide77.d a b*pj u| ≤ jtol
  res : ∀ u ∈ I, Rule g (X a b u) (Wide77.d a b) (pj u) (pr u)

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
end Early77.Verify

/-! # Match the seven kinds of panels to the physical contour data -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
open Mid77.Check (one one_fit qv qv_fit kv kv_fit)
open Mid77.Input (q_fits)
open Verify (Kind Curve)
set_option autoImplicit false

structure Limits where
  lo : Model
  hi : Model
  start : Model

def truncateM (v : Model) := (unit 3*v)*(half*half)
def input (k : Kind) (l0 a0 : ℤ) : Limits :=
  let A := literal a0
  let L := literal l0
  let Z := qv L
  match k with
  | .low => ⟨A,Z,Mid77.Input.q*(one-A)-one⟩
  | .patch => ⟨Z,ymM,-(kv L)⟩
  | .jump => ⟨ypM,truncateM ypM,one⟩
  | .base => ⟨Z,truncateM Z,one⟩
  | .ratio => ⟨ypM,Z,one⟩
  | .top => ⟨unit 0,htopM,one⟩
  | .wall => ⟨L,xmM,one⟩

noncomputable section
def curve (k : Kind) (F a : ℝ) : Curve := match k with
  | .low => Verify.lowC F a
  | .patch => Verify.patchC F
  | .jump => Verify.jumpC
  | .base => Verify.baseC F
  | .ratio => Verify.ratioC F
  | .top => Verify.topC
  | .wall => Verify.wallC F

theorem curve_kind (k : Kind) (F a : ℝ) : (curve k F a).kind = k := by cases k <;> rfl

structure Link (s : Limits) (c : Curve) : Prop where
  lo {x : ℝ} : |x| ≤ 1 → Fits x s.lo c.lo
  hi {x : ℝ} : |x| ≤ 1 → Fits x s.hi c.hi
  start : Fits 0 s.start c.start

private theorem truncated {x v : ℝ} {u : Model} (ht : |x| ≤ 1) (h : Fits x u v) :
    Fits x (truncateM u) (3*v/4) := by
  have hc : Fits x (unit 3) 3 := by simpa only [Int.cast_ofNat] using unit_fits (t:=x) 3
  rw [show 3*v/4=3*v*((1/2)*(1/2)) by ring]
  exact (hc.mul h ht).mul (half_fits.mul half_fits ht) ht

theorem link (k : Kind) {F : ℝ} {l0 a0 : ℤ} (hl : l F = val l0) :
    Link (input k l0 a0) (curve k F (val a0)) := by
  have lf {t : ℝ} : Fits t (literal l0) (l F) := hl.symm ▸ literal_fits l0
  have zf {t : ℝ} (ht : |t| ≤ 1) : Fits t (qv (literal l0)) (Z F) := qv_fit ht lf
  have zero : |(0:ℝ)| ≤ 1 := by norm_num
  cases k
  · exact ⟨fun _ => literal_fits a0, zf, (q_fits.mul (one_fit.sub (literal_fits a0)) zero).sub one_fit⟩
  · exact ⟨zf, fun _ => ym_fit, (kv_fit zero lf).neg⟩
  · exact ⟨fun _ => yp_fit, fun ht => truncated ht yp_fit, one_fit⟩
  · exact ⟨zf, fun ht => truncated ht (zf ht), one_fit⟩
  · exact ⟨fun _ => yp_fit, zf, one_fit⟩
  · refine ⟨?_,fun _ => htop_fit,one_fit⟩
    intro t _
    exact_mod_cast unit_fits (t:=t) 0
  · exact ⟨fun _ => lf,fun _ => xm_fit,one_fit⟩
end
end Early77.Cert

/-! # Polynomial residual models for the seven early-peak integrals -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
open Mid77.Check (one two sq hpoly)
open Verify (Kind)
set_option autoImplicit false

structure Arc where
  a : ℤ
  b : ℤ
  ji : ℤ
  jf : ℤ
  j : P
  f : P
  g : P
  e : P
  v : P
  u : P
  w : P

namespace Arc
variable (x : Arc) (k : Kind) (s : Limits)

def arg := Wide77.Check.affine (.dy x.a) (.dy x.b)
def dx := Wide77.Check.width (.dy x.a) (.dy x.b)
def gap := s.hi-s.lo
def width := x.dx*gap s
def line := s.lo+gap s*x.arg
def z := match k with
  | .low => s.lo+gap s*sq x.arg
  | .top | .wall => one
  | _ => x.line s
def dz := match k with
  | .low => two*gap s*x.arg
  | .top | .wall => unit 0
  | _ => gap s
def exponent := match k with
  | .low | .patch => Mid77.Input.m
  | _ => -Mid77.Input.m

def ode := x.z k s*exactP (diff x.j) + (exponent k*x.dz k s*x.dx)*exactP x.j
def deltaM := Mid77.Input.q-Mid77.Input.p
def e0 (z : Model) := Mid77.Input.q*(one-z)-one
def w0 (z : Model) := one-Mid77.Input.p+Mid77.Input.p*z
def hU := hpoly Mid77.Input.a3 Mid77.Input.a4 Mid77.Input.a5
def hW := hpoly Mid77.Input.a0 Mid77.Input.a1 Mid77.Input.a2

def square (v : P) := fast (exactP v) (exactP v)
def er (z : Model) (v : P) := deltaM*square v-e0 z
def wr (z : Model) (v : P) := deltaM*square v-w0 z

def turnU :=
  deltaM*sq x.arg*square x.u-e0 (x.z .low s)+exactP x.j

def turnF :=
  let z := x.z .low s
  fast (sq z*exactP x.j) (exactP (diff x.f)) - unit 4*x.width s*sq x.arg*exactP x.u*hU z

def ellipseP (jump : Bool) :=
  let z := x.line s
  let a := hU z*exactP x.e
  let b := hW z*exactP x.v
  if jump then a-b else a+b

def ellipseF (jump : Bool) := sq (x.line s)*exactP (diff x.f) +
  fast (x.width s*exactP x.j) (x.ellipseP s jump)

def patchF :=
  let z := x.line s
  fast (deltaM*sq z*(exactP x.e+exactP x.u)) (exactP (diff x.f)) - x.width s*hU z

def patchG :=
  let z := x.line s
  fast (deltaM*sq z*(exactP x.v+exactP x.w)) (exactP (diff x.g)) - x.width s*hW z

def topZ := bigAM-deltaM*sq (s.hi*x.arg)*qInvM
def topF := Mid77.Input.q*sq (x.topZ s)*exactP (diff x.f) + two*x.width s*hU (x.topZ s)
def wallF := DregM (x.line s)*exactP (diff x.f)-x.width s*NregM (x.line s)

def integral := if k = .patch then Wide77.Check.integral x.g-Wide77.Check.integral x.f
  else Wide77.Check.integral x.f

end Arc
end Early77.Cert

/-! # The coordinate models as polynomials on the unit interval -/
namespace Early77.Cert.Arc
open MidChord.Poly MidChord.Poly.Model
open Mid77.Input (m_fits q_fits p_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
open Mid77.Check (one_fit two_fit sq_fit hpoly_fit)
open Verify (Curve X)
noncomputable section
set_option autoImplicit false
variable (x : Arc) {s : Limits} {c : Curve} {t y : ℝ} {v : Model}
local notation "a₀" => X (val x.a) (val x.b) t
local notation "d₀" => Wide77.d (val x.a) (val x.b)

theorem fitArg (ht : |t| ≤ 1) : Fits t x.arg a₀ :=
  Wide77.Check.affine_fits (.dy x.a) (.dy x.b) ht

theorem fitDX (ht : |t| ≤ 1) : Fits t x.dx d₀ :=
  Wide77.Check.width_fits (.dy x.a) (.dy x.b) ht

theorem fitGap (hx : Link s c) (ht : |t| ≤ 1) : Fits t (gap s) c.gap :=
  (hx.hi ht).sub (hx.lo ht)

theorem fitWidth (hx : Link s c) (ht : |t| ≤ 1) : Fits t (x.width s) (d₀*c.gap) :=
  (x.fitDX ht).mul (fitGap hx ht) ht

theorem fitLine (hx : Link s c) (ht : |t| ≤ 1) : Fits t (x.line s) (c.line a₀) :=
  (hx.lo ht).add ((fitGap hx ht).mul (x.fitArg ht) ht)

theorem fitLow (hx : Link s c) (ht : |t| ≤ 1) : Fits t (x.z .low s) (c.lo+c.gap*a₀^2) :=
  (hx.lo ht).add ((fitGap hx ht).mul (sq_fit (x.fitArg ht) ht) ht)

private theorem fitZ (hx : Link s c) (ht : |t| ≤ 1) : Fits t (x.z c.kind s) (c.z a₀) := by
  have h := x.fitLow hx ht
  have hl := x.fitLine hx ht
  cases c with
  | mk a b d e => cases a <;> first | exact hl | exact h | exact one_fit

private theorem fitDer (hx : Link s c) (ht : |t| ≤ 1) : Fits t (x.dz c.kind s) (c.dz a₀) := by
  have h := fitGap hx ht
  have hl := (two_fit.mul h ht).mul (x.fitArg ht) ht
  have hz : Fits t (unit 0) 0 := by simpa only [Int.cast_zero] using unit_fits (t:=t) 0
  cases c with
  | mk a b d e => cases a <;> first | exact h | exact hl | exact hz

private theorem fitM (c : Curve) : Fits t (exponent c.kind) c.m := by
  cases c with
  | mk a b d e =>
    cases a
    · exact m_fits
    · exact m_fits
    all_goals exact m_fits.neg

theorem fitOde (hx : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.ode c.kind s) (c.z a₀*deriv (eval x.j) t + c.m*c.dz a₀*d₀*eval x.j t) := by
  rw [(eval_der x.j t).deriv]
  exact ((x.fitZ hx ht).mul (exact_fits _) ht).add
    ((((fitM c).mul (x.fitDer hx ht) ht).mul (x.fitDX ht) ht).mul (exact_fits _) ht)

theorem delta_fit : Fits t deltaM delta :=
  q_fits.sub p_fits

theorem e_fit (ht : |t| ≤ 1) (h : Fits t v y) : Fits t (e0 v) (q*(1-y)-1) :=
  (q_fits.mul (one_fit.sub h) ht).sub one_fit
theorem w_fit (ht : |t| ≤ 1) (h : Fits t v y) : Fits t (w0 v) (1-p+p*y) :=
  (one_fit.sub p_fits).add (p_fits.mul h ht)
theorem u_fit (ht : |t| ≤ 1) (h : Fits t v y) : Fits t (hU v) (H₂ y) :=
  hpoly_fit ht a3_fits a4_fits a5_fits h
theorem v_fit (ht : |t| ≤ 1) (h : Fits t v y) : Fits t (hW v) (H₁ y) :=
  hpoly_fit ht a0_fits a1_fits a2_fits h
theorem square_fit (P : P) (ht : |t| ≤ 1) : Fits t (square P) ((eval P t)^2) := by
  rw [square,fast_eq]
  exact sq_fit (exact_fits P) ht
theorem er_fit (P : P) (ht : |t| ≤ 1) (h : Fits t v y) :
    Fits t (er v P) (delta*(eval P t)^2-(q*(1-y)-1)) :=
  (delta_fit.mul (square_fit P ht) ht).sub (e_fit ht h)
theorem wr_fit (P : P) (ht : |t| ≤ 1) (h : Fits t v y) :
    Fits t (wr v P) (delta*(eval P t)^2-(1-p+p*y)) :=
  (delta_fit.mul (square_fit P ht) ht).sub (w_fit ht h)
end
end Early77.Cert.Arc

/-! # Real residuals enclosed by the polynomial models -/
namespace Early77.Cert.Arc
open MidChord.Poly MidChord.Poly.Model
open Mid77.Input (q_fits)
open Mid77.Check (two_fit sq_fit)
open Verify (Curve X parts)
noncomputable section
set_option autoImplicit false
variable (x : Arc) {s : Limits} {c : Curve} {t : ℝ}
local notation "a₀" => X (val x.a) (val x.b) t
local notation "h₀" => Wide77.d (val x.a) (val x.b)*c.gap
local notation "z₀" => c.line a₀
local notation "y₀" => c.lo+c.gap*a₀^2
local notation "j₀" => eval x.j t
local notation "f₀" => eval (diff x.f) t
local notation "g₀" => eval (diff x.g) t

theorem fitTurnU (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.turnU s) (delta*a₀^2*(eval x.u t)^2-(q*(1-y₀)-1)+j₀) := by
  have hu := (delta_fit.mul (sq_fit (x.fitArg ht) ht) ht).mul (square_fit x.u ht) ht
  exact (hu.sub (e_fit ht (x.fitLow h ht))).add (exact_fits _)

theorem fitTurnF (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.turnF s) (y₀^2*j₀*f₀-4*h₀*a₀^2*eval x.u t*H₂ y₀) := by
  simp only [turnF,fast_eq]
  have hz := x.fitLow h ht
  have h4 : Fits t (unit 4) 4 := by simpa only [Int.cast_ofNat] using unit_fits (t:=t) 4
  have hd := (h4.mul (x.fitWidth h ht) ht).mul (sq_fit (x.fitArg ht) ht) ht
  exact (((sq_fit hz ht).mul (exact_fits _) ht).mul (exact_fits _) ht).sub
    ((hd.mul (exact_fits _) ht).mul (u_fit ht hz) ht)

theorem fitEllipse (jump : Bool) (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.ellipseF s jump) (z₀^2*f₀+h₀*j₀*parts jump z₀ (eval x.e t) (eval x.v t)) := by
  have hz := x.fitLine h ht
  have ha := (u_fit ht hz).mul (exact_fits x.e) ht
  have hb := (v_fit ht hz).mul (exact_fits x.v) ht
  have hh : Fits t (x.ellipseP s jump) (parts jump z₀ (eval x.e t) (eval x.v t)) := by
    cases jump
    · exact ha.add hb
    · exact ha.sub hb
  simp only [ellipseF,fast_eq]
  exact ((sq_fit hz ht).mul (exact_fits _) ht).add (((x.fitWidth h ht).mul (exact_fits _) ht).mul hh ht)

theorem fitPatchF (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.patchF s) (delta*z₀^2*(eval x.e t+eval x.u t)*f₀-h₀*H₂ z₀) := by
  have hz := x.fitLine h ht
  simp only [patchF,fast_eq]
  have ha := (delta_fit.mul (sq_fit hz ht) ht).mul ((exact_fits x.e).add (exact_fits x.u)) ht
  exact (ha.mul (exact_fits _) ht).sub ((x.fitWidth h ht).mul (u_fit ht hz) ht)

theorem fitPatchG (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.patchG s) (delta*z₀^2*(eval x.v t+eval x.w t)*g₀-h₀*H₁ z₀) := by
  have hz := x.fitLine h ht
  simp only [patchG,fast_eq]
  have ha := (delta_fit.mul (sq_fit hz ht) ht).mul ((exact_fits x.v).add (exact_fits x.w)) ht
  exact (ha.mul (exact_fits _) ht).sub ((x.fitWidth h ht).mul (v_fit ht hz) ht)

theorem fitTop (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.topF s) (q*(EllipseRef77.zu (c.hi*a₀))^2*f₀+2*h₀*H₂ (EllipseRef77.zu (c.hi*a₀))) := by
  have hz : Fits t (x.topZ s) (EllipseRef77.zu (c.hi*a₀)) := by
    rw [EllipseRef77.zu,div_eq_mul_inv]
    exact bigA_fit.sub ((delta_fit.mul (sq_fit ((h.hi ht).mul (x.fitArg ht) ht) ht) ht).mul qInv_fit ht)
  exact ((q_fits.mul (sq_fit hz ht) ht).mul (exact_fits _) ht).add
    ((two_fit.mul (x.fitWidth h ht) ht).mul (u_fit ht hz) ht)

theorem fitWall (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.wallF s) (Dreg z₀*f₀-h₀*Nreg z₀) := by
  have hz := x.fitLine h ht
  exact ((Dreg_fit ht hz).mul (exact_fits _) ht).sub ((x.fitWidth h ht).mul (Nreg_fit ht hz) ht)
end
end Early77.Cert.Arc

/-! # Integer checks on the residuals of a polynomial panel -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Kind)
set_option autoImplicit false

def small (v : Model) : Prop := v.absSize*10^105 ≤ Dyadic.S
def tighter (v : Model) : Prop := v.absSize*10^110 ≤ Dyadic.S
def nonneg (v : P) : Prop := wt v.tail ≤ v.headD 0
def bounded (v : P) : Prop := wt (diff v) ≤ 10^6*Dyadic.S
instance (v : Model) : Decidable (small v) := by unfold small; infer_instance
instance (v : Model) : Decidable (tighter v) := by unfold tighter; infer_instance
instance (v : P) : Decidable (nonneg v) := by unfold nonneg; infer_instance
instance (v : P) : Decidable (bounded v) := by unfold bounded; infer_instance

namespace Arc
variable (x : Arc) (s : Limits)

def roots : Prop := nonneg x.e ∧ nonneg x.v ∧ small (er (x.line s) x.e) ∧ small (wr (x.line s) x.v)
instance : Decidable (x.roots s) := by unfold roots; infer_instance

def check (k : Kind) : Prop := match k with
  | .low => nonneg x.u ∧ small (x.turnU s) ∧ small (x.turnF s) ∧ bounded x.f
  | .patch => x.roots s ∧ nonneg x.u ∧ nonneg x.w ∧
      small (er (x.line s) x.u+exactP x.j) ∧ small (wr (x.line s) x.w-exactP x.j) ∧
      small (x.patchF s) ∧ small (x.patchG s) ∧ bounded x.f ∧ bounded x.g
  | .jump => x.roots s ∧ small (x.ellipseF s true)
  | .base => x.roots s ∧ small (x.ellipseF s false)
  | .ratio => True
  | .top => small (x.topF s)
  | .wall => small (x.wallF s)
instance (k : Kind) : Decidable (x.check s k) := by cases k <;> unfold check <;> infer_instance

structure Valid (k : Kind) : Prop where
  le : x.a ≤ x.b
  ini : |atZ x.j (-1)-x.ji| * 10^110 ≤ Dyadic.S
  term : |atZ x.j 1-x.jf| * 10^110 ≤ Dyadic.S
  ode : tighter (x.ode k s)
  res : x.check s k
end Arc
end Early77.Cert

/-! # Soundness of the integer residual checks -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Curve Rule Panel Panels Kind X tol jtol)
noncomputable section
set_option autoImplicit false
variable {x : Arc} {s : Limits} {c : Curve} {t y : ℝ} {v : Model}
local notation "S₀" => MidChord.Poly.S

private theorem error_of_size {e : ℤ} {n : ℕ}
    (hs : (S₀:ℝ)*|y| ≤ e) (he : e*10^n ≤ S₀) : |y| ≤ 1/10^n := by
  have hh : (e:ℝ)*10^n ≤ S₀ := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S₀:ℝ)*(1/10^n) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) MidChord.Poly.Sp

theorem tinyErr (ht : |t| ≤ 1) (hv : Fits t v y) (h : small v) : |y| ≤ tol :=
  error_of_size (hv.size ht) h

theorem markerErr (ht : |t| ≤ 1) (hv : Fits t v y) (h : tighter v) : |y| ≤ jtol :=
  error_of_size (hv.size ht) h

private theorem marker {p : P} {z ji : ℤ} (he : |atZ p z-ji| * 10^110 ≤ S₀) :
    |eval p z-val ji| ≤ jtol := by
  have h : (S₀:ℝ)*|eval p z-val ji| = ((|atZ p z-ji|:ℤ):ℝ) := by
    rw [eval,val,atZ_ev,← sub_div,abs_div,abs_of_pos MidChord.Poly.Sp,mul_div_cancel₀ _ MidChord.Poly.Sp.ne',Int.cast_abs,Int.cast_sub]
  exact error_of_size h.le he

private theorem pos {p : P} (ht : |t| ≤ 1) (h : nonneg p) : 0 ≤ eval p t :=
  div_nonneg (ev_pos _ h ht) MidChord.Poly.Sp.le

private theorem size {p : P} (ht : |t| ≤ 1) (h : bounded p) : |eval (diff p) t| ≤ 10^6 := by
  rw [eval,abs_div,abs_of_pos MidChord.Poly.Sp,div_le_iff₀ MidChord.Poly.Sp]
  have hd : (wt (diff p):ℝ) ≤ 10^6*S₀ := by
    unfold bounded at h
    exact_mod_cast h
  exact (MidChord.Poly.bound _ ht).trans hd

namespace Arc
local notation "a₀" => X (val x.a) (val x.b) t
local notation "d₀" => Wide77.d (val x.a) (val x.b)
local notation "f₀" => eval (diff x.f) t
local notation "g₀" => eval (diff x.g) t

def density (x : Arc) (k : Kind) (t : ℝ) :=
  if k = .patch then eval (diff x.g) t-eval (diff x.f) t else eval (diff x.f) t

private theorem checked_roots (ht : |t| ≤ 1) (hl : Link s c) (hv : x.roots s) :
    Verify.Roots (c.line a₀) (eval x.e t) (eval x.v t) := by
  obtain ⟨ha,hb,hc,hd⟩ := hv
  have hz := x.fitLine hl ht
  exact ⟨pos ht ha,pos ht hb,tinyErr ht (er_fit x.e ht hz) hc,tinyErr ht (wr_fit x.v ht hz) hd⟩

theorem rule (ht : |t| ≤ 1) (hl : Link s c) (h : x.check s c.kind) :
    Rule c a₀ d₀ (eval x.j t) (x.density c.kind t) := by
  rcases c with ⟨k,L,R,i⟩
  cases k
  · obtain ⟨ha,hb,hc,hd⟩ := h
    exact ⟨eval x.u t,pos ht ha,tinyErr ht (x.fitTurnU hl ht) hb,tinyErr ht (x.fitTurnF hl ht) hc,size ht hd⟩
  · obtain ⟨hr,ha,hb,hc,hd,he,hf,hg,hh⟩ := h
    have hz := x.fitLine hl ht
    refine ⟨eval x.e t,eval x.v t,eval x.u t,eval x.w t,f₀,g₀,?_,rfl⟩
    exact ⟨checked_roots ht hl hr,pos ht ha,pos ht hb,
      tinyErr ht ((er_fit x.u ht hz).add (exact_fits _)) hc,
      tinyErr ht ((wr_fit x.w ht hz).sub (exact_fits _)) hd,
      tinyErr ht (x.fitPatchF hl ht) he,tinyErr ht (x.fitPatchG hl ht) hf,size ht hg,size ht hh⟩
  · exact ⟨eval x.e t,eval x.v t,checked_roots ht hl h.1,tinyErr ht (x.fitEllipse true hl ht) h.2⟩
  · exact ⟨eval x.e t,eval x.v t,checked_roots ht hl h.1,tinyErr ht (x.fitEllipse false hl ht) h.2⟩
  · exact True.intro
  · exact tinyErr ht (x.fitTop hl ht) h
  · exact tinyErr ht (x.fitWall hl ht) h

theorem Valid.panel (p : x.Valid s c.kind) (h : Link s c) :
    Panel c (val x.a) (val x.b) (val x.ji) (val x.jf) (eval x.j) (x.density c.kind) where
  le := div_le_div_of_nonneg_right (Int.cast_le.mpr p.le) MidChord.Poly.Sp.le
  dj := fun u => (eval_der x.j u).differentiableAt
  cr := by
    unfold density
    split_ifs
    · exact (Model.continuous _).sub (Model.continuous _)
    · exact Model.continuous _
  ini := by simpa only [Int.cast_neg,Int.cast_one] using marker p.ini
  term := by simpa only [Int.cast_one] using marker p.term
  ode t ht := markerErr (abs_le.mpr ht) (x.fitOde h (abs_le.mpr ht)) p.ode
  res t ht := rule (abs_le.mpr ht) h p.res

theorem integral_eq (x : Arc) (k : Kind) :
    (∫ t in (-1:ℝ)..1, x.density k t) = val (x.integral k) := by
  unfold density integral
  split_ifs
  · rw [intervalIntegral.integral_sub ((Model.continuous _).intervalIntegrable _ _)
      ((Model.continuous _).intervalIntegrable _ _),Wide77.Check.int_eq,Wide77.Check.int_eq]
    unfold val
    rw [Int.cast_sub,sub_div]
  · exact Wide77.Check.int_eq _

end Arc
end
end Early77.Cert

/-! # Joining polynomial panels at their common markers -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Curve Kind)
noncomputable section
set_option autoImplicit false
variable {k : Kind} {F : ℝ} {l0 a0 : ℤ} {c : Curve}
variable {n m : ℕ} {a b d ji jm jf i j : ℤ}

def Sum (g : Curve) (n : ℕ) (a b ji jf i : ℤ) :=
  Verify.Panels g n (val a) (val b) (val ji) (val jf) (val i)

theorem Arc.Valid.one {x : Arc} (h : x.Valid (input k l0 a0) k) (hl : l F=val l0)
    (he : x.integral k=i) : Sum (curve k F (val a0)) 1 x.a x.b x.ji x.jf i := by
  have hx : x.Valid (input k l0 a0) (curve k F (val a0)).kind := by rw [curve_kind]; exact h
  have hh := Verify.Panels.one (hx.panel (link k hl))
  rw [curve_kind,Arc.integral_eq,he] at hh
  exact hh

theorem join (u : Sum c n a b ji jm i) (v : Sum c m b d jm jf j) :
    Sum c (n+m) a d ji jf (i+j) := by
  unfold Sum
  rw [Wide77.Check.val_add]
  exact Verify.Panels.add u v

theorem Sum.replace {r : ℤ} (h : Sum c n a b ji jf i)
    (hm : i = r) : Sum c n a b ji jf r := hm ▸ h

theorem Sum.all (h : Sum (curve k F (val a0)) n 0 Dyadic.S ji jf i)
    (hl : l F=val l0) (ht : n ≤ 500) (hi : tighter (literal ji-(input k l0 a0).start)) :
    Verify.Sum (curve k F (val a0)) (val jf) (val i) := by
  have hv := (link k (a0:=a0) hl).start
  refine ⟨n,ht,val ji,markerErr (by norm_num : |(0:ℝ)| ≤ 1) ((literal_fits ji).sub hv) hi,?_⟩
  unfold Sum at h
  have h1 : val Dyadic.S = 1 := div_self MidChord.Poly.Sp.ne'
  have h0 : val 0 = 0 := by rw [val,Int.cast_zero,zero_div]
  simpa only [h0,h1] using h

end
end Early77.Cert
