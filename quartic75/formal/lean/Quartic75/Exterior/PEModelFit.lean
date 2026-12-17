import Quartic75.Exterior.PEModel

/-! # Real residuals enclosed by the polynomial models -/
namespace PeakEarly.Cert.Arc
open MidChord.Poly MidChord.Poly.Model
open MidChord.Input (q_fits)
open MidChord.Check (two_fit sq_fit)
open Verify (Curve X parts)
noncomputable section
set_option autoImplicit false
variable (x : Arc) {s : Limits} {c : Curve} {t : ℝ}
local notation "a₀" => X (val x.a) (val x.b) t
local notation "h₀" => WideChord.d (val x.a) (val x.b)*c.gap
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
    Fits t (x.topF s) (q*(EllipseRef.zu (c.hi*a₀))^2*f₀+2*h₀*H₂ (EllipseRef.zu (c.hi*a₀))) := by
  have hz : Fits t (x.topZ s) (EllipseRef.zu (c.hi*a₀)) := by
    rw [EllipseRef.zu,div_eq_mul_inv]
    exact bigA_fit.sub ((delta_fit.mul (sq_fit ((h.hi ht).mul (x.fitArg ht) ht) ht) ht).mul qInv_fit ht)
  exact ((q_fits.mul (sq_fit hz ht) ht).mul (exact_fits _) ht).add
    ((two_fit.mul (x.fitWidth h ht) ht).mul (u_fit ht hz) ht)

theorem fitWall (h : Link s c) (ht : |t| ≤ 1) :
    Fits t (x.wallF s) (Dreg z₀*f₀-h₀*Nreg z₀) := by
  have hz := x.fitLine h ht
  exact ((Dreg_fit ht hz).mul (exact_fits _) ht).sub ((x.fitWidth h ht).mul (Nreg_fit ht hz) ht)
end
end PeakEarly.Cert.Arc
