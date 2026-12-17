import Quartic75.Exterior.PEPoly

/-! # The coordinate models as polynomials on the unit interval -/
namespace PeakEarly.Cert.Arc
open MidChord.Poly MidChord.Poly.Model
open MidChord.Input (m_fits q_fits p_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
open MidChord.Check (one_fit two_fit sq_fit hpoly_fit)
open Verify (Curve X)
noncomputable section
set_option autoImplicit false
variable (x : Arc) {s : Limits} {c : Curve} {t y : ℝ} {v : Model}
local notation "a₀" => X (val x.a) (val x.b) t
local notation "d₀" => WideChord.d (val x.a) (val x.b)

theorem fitArg (ht : |t| ≤ 1) : Fits t x.arg a₀ :=
  WideChord.Check.affine_fits (.dy x.a) (.dy x.b) ht

theorem fitDX (ht : |t| ≤ 1) : Fits t x.dx d₀ :=
  WideChord.Check.width_fits (.dy x.a) (.dy x.b) ht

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
  | mk a b d e => cases a <;> first | exact m_fits | exact m_fits.neg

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
end PeakEarly.Cert.Arc
