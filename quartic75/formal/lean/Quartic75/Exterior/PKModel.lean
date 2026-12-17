import Quartic75.Exterior.PKArcData

/-! # Analytic meaning of the integer residual checks -/
namespace PKChord.Cert.ArcData
open MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one_fit two_fit sq_fit hpoly_fit)
open MidChord.Input (q_fits p_fits m_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
open Quartic75 Dyadic Panel
noncomputable section
set_option autoImplicit false
variable (s : ArcData) {t : ℝ} {r0 u0 : ℤ}
local notation "x₀" => X (val s.a) (val s.b) t
local notation "d₀" => d (val s.a) (val s.b)
local notation "l" => ell r0

private theorem fitArg (ht : |t| ≤ 1) : Fits t s.arg x₀ :=
  WideChord.Check.affine_fits (.dy s.a) (.dy s.b) ht

private theorem fitJac (ht : |t| ≤ 1) : Fits t s.jac d₀ :=
  WideChord.Check.width_fits (.dy s.a) (.dy s.b) ht

local notation "L" => PKChord.b l
local notation "U" => val u0
local notation "z₀" => zz L U x₀
local notation "t₀" => PKChord.t x₀

private theorem fitThree : Fits t three 3 := by
  rw [show (3:ℝ)=2+1 by norm_num]
  exact two_fit.add one_fit

private theorem fitSix (ht : |t| ≤ 1) : Fits t six 6 := by
  rw [show (6:ℝ)=2*3 by norm_num]
  exact two_fit.mul fitThree ht

private theorem fitRoll (ht : |t| ≤ 1) : Fits t s.roll t₀ :=
  (s.fitArg ht).mul (one_fit.sub (s.fitArg ht)) ht

private theorem fitGap (hp : 0 < tauR r0) : Fits t (gap r0 u0) (L-U) :=
  (b_fit hp).sub (literal_fits u0)

private theorem fitLevel (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.level r0 u0) z₀ := by
  have hu := s.fitArg ht
  exact (b_fit hp).sub ((fitGap hp).mul ((sq_fit hu ht).mul (fitThree.sub (two_fit.mul hu ht)) ht) ht)

theorem fitOde (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.ode r0 u0) (z₀*deriv (eval s.j) t + 6*Chart.m*d₀*(L-U)*t₀*eval s.j t) := by
  rw [(eval_der s.j t).deriv]
  have hf := (s.fitLevel (u0:=u0) hp ht).mul (exact_fits (diff s.j)) ht
  have hg := (((fitSix ht).mul m_fits ht).mul (s.fitJac ht) ht).mul (fitGap (u0:=u0) hp) ht
  exact hf.add ((hg.mul (s.fitRoll ht) ht).mul (exact_fits _) ht)

theorem fitV (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.vres r0 u0)
      (eval s.j t*(ChordForm.delta*t₀^2*(eval s.v t)^2 - (Data.q:ℝ)*(1-z₀)+1)+tau l) := by
  simp only [vres,fast_eq]
  have ha := sq_fit (s.fitRoll ht) ht
  have hu := ((q_fits.sub p_fits).mul ha ht).mul (sq_fit (exact_fits s.v) ht) ht
  have hv := q_fits.mul (one_fit.sub (s.fitLevel (u0:=u0) hp ht)) ht
  exact ((exact_fits s.j).mul ((hu.sub hv).add one_fit) ht).add (tauM_fit hp ht)

theorem fitW (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.wres r0 u0)
      (eval s.j t*(ChordForm.delta*(eval s.w t)^2 - 1 + (Data.p:ℝ) -
        (Data.p:ℝ)*z₀)-tau l) := by
  simp only [wres,fast_eq]
  have hu := (q_fits.sub p_fits).mul (sq_fit (exact_fits s.w) ht) ht
  have hw := ((hu.sub one_fit).add p_fits).sub (p_fits.mul (s.fitLevel (u0:=u0) hp ht) ht)
  exact ((exact_fits s.j).mul hw ht).sub (tauM_fit hp ht)

private theorem fitTerms (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.terms r0 u0 sym) (PKChord.M sym z₀ (t₀*eval s.v t) (eval s.w t)) := by
  have hz := s.fitLevel (u0:=u0) hp ht
  have hv := (hpoly_fit ht a3_fits a4_fits a5_fits hz).mul ((s.fitRoll ht).mul (exact_fits s.v) ht) ht
  have hw := (hpoly_fit ht a0_fits a1_fits a2_fits hz).mul (exact_fits s.w) ht
  cases sym
  · exact hv.add hw
  · exact two_fit.mul hv ht

theorem fitDensity (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.density r0 u0 sym)
      (z₀^2*eval (diff s.prim) t -
        6*d₀*(L-U)*t₀*eval s.j t*PKChord.M sym z₀ (t₀*eval s.v t) (eval s.w t)) := by
  rw [density,fast_eq]
  have h := (((fitSix ht).mul (s.fitJac ht) ht).mul (fitGap (u0:=u0) hp) ht).mul (s.fitRoll ht) ht
  exact ((sq_fit (s.fitLevel hp ht) ht).mul (exact_fits _) ht).sub
    ((h.mul (exact_fits _) ht).mul (s.fitTerms sym hp ht) ht)

end
end PKChord.Cert.ArcData
