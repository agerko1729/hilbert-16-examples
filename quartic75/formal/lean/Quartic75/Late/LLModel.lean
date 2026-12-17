import Quartic75.Late.LLArcData

/-! # Analytic meaning of the integer residual checks -/
namespace LateChord.Cert.ArcData
open MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one_fit two_fit sq_fit hpoly_fit)
open MidChord.Input (q_fits p_fits m_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
open Quartic75 Dyadic
noncomputable section
set_option autoImplicit false
variable (s : ArcData) {t : ℝ} {r0 : ℤ}
local notation "x₀" => X (val s.a) (val s.b) t
local notation "d₀" => d (val s.a) (val s.b)
local notation "l" => ell r0

private theorem fitArg (ht : |t| ≤ 1) : Fits t s.arg x₀ :=
  WideChord.Check.affine_fits (.dy s.a) (.dy s.b) ht

private theorem fitJac (ht : |t| ≤ 1) : Fits t s.jac d₀ :=
  WideChord.Check.width_fits (.dy s.a) (.dy s.b) ht

theorem fitOde (ht : |t| ≤ 1) :
    Fits t s.ode ((1-x₀^2)*deriv (eval s.j) t + 2*Chart.m*d₀*x₀*eval s.j t) := by
  rw [(eval_der s.j t).deriv]
  have ha := s.fitArg ht
  have hf := (one_fit.sub (sq_fit ha ht)).mul (exact_fits (diff s.j)) ht
  have hg := ((two_fit.mul m_fits ht).mul (s.fitJac ht) ht).mul ha ht
  exact hf.add (hg.mul (exact_fits _) ht)

private theorem fitLevel (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.level r0) (z l x₀) :=
  (r_fit hp).mul (one_fit.sub (sq_fit (s.fitArg ht) ht)) ht

theorem fitV (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.vres r0)
      (eval s.j t*(ChordForm.delta*x₀^2*(eval s.v t)^2 - (Data.q:ℝ)*r l*x₀^2 + tau l) - tau l) := by
  simp only [vres,fast_eq]
  have ha := sq_fit (s.fitArg ht) ht
  have hu := ((q_fits.sub p_fits).mul ha ht).mul (sq_fit (exact_fits s.v) ht) ht
  have hv := (q_fits.mul (r_fit hp) ht).mul ha ht
  have hw := tauM_fit hp ht
  exact ((exact_fits s.j).mul ((hu.sub hv).add hw) ht).sub hw

theorem fitW (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.wres r0)
      (eval s.j t*(ChordForm.delta*(eval s.w t)^2 - 1 + (Data.p:ℝ) -
        (Data.p:ℝ)*z l x₀) + tau l) := by
  simp only [wres,fast_eq]
  have hu := (q_fits.sub p_fits).mul (sq_fit (exact_fits s.w) ht) ht
  have hw := ((hu.sub one_fit).add p_fits).sub (p_fits.mul (s.fitLevel hp ht) ht)
  exact ((exact_fits s.j).mul hw ht).add (tauM_fit hp ht)

private theorem fitTerms (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.terms r0 sym) (parts sym (z l x₀) x₀ (eval s.v t) (eval s.w t)) := by
  have ha := s.fitArg ht
  have hz := s.fitLevel hp ht
  have hv := ((hpoly_fit ht a3_fits a4_fits a5_fits hz).mul
    (sq_fit ha ht) ht).mul (exact_fits s.v) ht
  have hw := ((hpoly_fit ht a0_fits a1_fits a2_fits hz).mul ha ht).mul (exact_fits s.w) ht
  cases sym
  · exact hv.add hw
  · exact two_fit.mul hv ht

theorem fitDensity (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.density r0 sym)
      ((z l x₀)^2*eval (diff s.prim) t -
        d₀*2*r l*eval s.j t*parts sym (z l x₀) x₀ (eval s.v t) (eval s.w t)) := by
  rw [density,fast_eq]
  have h := ((s.fitJac ht).mul two_fit ht).mul (r_fit hp) ht
  exact ((sq_fit (s.fitLevel hp ht) ht).mul (exact_fits _) ht).sub
    ((h.mul (exact_fits _) ht).mul (s.fitTerms sym hp ht) ht)

end
end LateChord.Cert.ArcData
