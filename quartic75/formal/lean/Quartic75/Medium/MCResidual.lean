import Quartic75.Medium.MCInput
import Quartic75.Medium.MCCheck
import Quartic75.Medium.MCDensityBase

/-! # Polynomial enclosures of the four residuals -/
namespace MidChord.Check
open Input Poly
open Poly.Model hiding p
open Quartic75 Dyadic
set_option autoImplicit false

def wallU (x : Model) := c*x-e*(-d)
def wallW (x : Model) := e*x+c*(-d)
def qv (x : Model) := one - sq x - sq d
def kv (x : Model) := one - p * sq (wallU x) - q * sq (wallW x)

def ha := p * sq c + q * sq e
def hb := (q-p)*c*e*d
def hpoly (u v w z : Model) := (m-one)*u + m*v*z + (m+threehalf)*w*(sq z)
def H1 (x : Model) := hpoly a0 a1 a2 (qv x)
def H2 (x : Model) := hpoly a3 a4 a5 (qv x)
def V (x u w : Model) := H1 x*w - H2 x*u

def A1 (z : Model) := a0 + a1*z + a2*sq z
def A2 (z : Model) := a3 + a4*z + a5*sq z
def evE (x : Model) := A1 (qv x)*wallW x - A2 (qv x)*wallU x
def evT (x : Model) := t0+t1*x+t3*(x*sq x)+t5*(x*sq (sq x))
def D (x : Model) := m*sq (qv x)*sq (kv x)
def N (x : Model) := (m*(evE x-g*kv x)-evT x) *
  ((-two*x)*m*kv x + two*(hb-ha*x)*qv x) + two*x*m*kv x*V x (wallU x) (wallW x)

namespace Sample
def wall (s : Sample) := exactP s.k - kv s.x
def ode (s : Sample) := qv s.x*exactP (diff s.k) -
  m*s.x*(literal s.b-literal s.l)*exactP s.k
def squareU (s : Sample) := (q-p)*sq (exactP s.u) - (q*(one-qv s.x)-one+exactP s.k)
def squareW (s : Sample) := (q-p)*sq (exactP s.w) - (one-p*(one-qv s.x)-exactP s.k)
def density (s : Sample) := (D s.x*exactP s.r - N s.x)*exactP s.k +
  two*s.x*m*sq (kv s.x)*V s.x (exactP s.u) (exactP s.w)
end Sample

noncomputable section
variable {x u w z t : ℝ} {xm um wm zm : Model} (ht : |t| ≤ 1)

theorem Sample.fitX (s : Sample) (ht : |t| ≤ 1) :
    Fits t s.x (X (val s.l) (val s.b) t) := by
  have hl := literal_fits (t:=t) s.l
  have hr := literal_fits (t:=t) s.b
  unfold X
  simp only [div_eq_mul_inv]
  have h : Fits t half 2⁻¹ := by simpa only [one_div] using half_fits (t:=t)
  exact ((hl.add hr).mul h ht).add (((hr.sub hl).mul arg_fit ht).mul h ht)

include ht
theorem wallU_fit (h : Fits t xm x) : Fits t (wallU xm) (ChordForm.wallU x) :=
  (c_fits.mul h ht).sub (e_fits.mul d_fits.neg ht)
theorem wallW_fit (h : Fits t xm x) : Fits t (wallW xm) (ChordForm.wallW x) :=
  (e_fits.mul h ht).add (c_fits.mul d_fits.neg ht)

theorem qv_fit (h : Fits t xm x) : Fits t (qv xm) (Q x) := by
  rw [Q,Contact.Q,Chart.Q_formula,neg_sq]
  exact (one_fit.sub (sq_fit h ht)).sub (sq_fit d_fits ht)

theorem kv_fit (h : Fits t xm x) : Fits t (kv xm) (K x) :=
  (one_fit.sub (p_fits.mul (sq_fit (wallU_fit ht h) ht) ht)).sub
    (q_fits.mul (sq_fit (wallW_fit ht h) ht) ht)

theorem ha_fit : Fits t ha Contact.a :=
  (p_fits.mul (sq_fit c_fits ht) ht).add (q_fits.mul (sq_fit e_fits ht) ht)
theorem hb_fit : Fits t hb Contact.b :=
  ((((q_fits.sub p_fits).mul c_fits ht).mul e_fits ht).mul d_fits ht)

theorem hpoly_fit (hu : Fits t um u) (hv : Fits t xm x)
    (hw : Fits t wm w) (hz : Fits t zm z) :
    Fits t (hpoly um xm wm zm) (ChordForm.H u x w z) :=
  (((m_fits.sub one_fit).mul hu ht).add ((m_fits.mul hv ht).mul hz ht)).add
    (((m_fits.add threehalf_fit).mul hw ht).mul (sq_fit hz ht) ht)

theorem V_fit (h : Fits t xm x) (hu : Fits t um u) (hw : Fits t wm w) :
    Fits t (V xm um wm) (ChordForm.H₁ (Q x)*w - ChordForm.H₂ (Q x)*u) :=
  ((hpoly_fit ht a0_fits a1_fits a2_fits (qv_fit ht h)).mul hw ht).sub
    ((hpoly_fit ht a3_fits a4_fits a5_fits (qv_fit ht h)).mul hu ht)

theorem E_fit (h : Fits t xm x) :
    Fits t (evE xm) (ChordForm.E (Q x) (ChordForm.wallU x) (ChordForm.wallW x)) := by
  have hq := qv_fit ht h
  have h1 := (a0_fits.add (a1_fits.mul hq ht)).add (a2_fits.mul (sq_fit hq ht) ht)
  have h2 := (a3_fits.add (a4_fits.mul hq ht)).add (a5_fits.mul (sq_fit hq ht) ht)
  exact (h1.mul (wallW_fit ht h) ht).sub (h2.mul (wallU_fit ht h) ht)

theorem T_fit (h : Fits t xm x) : Fits t (evT xm) (Aux.T x) := by
  rw [Aux.T, show x^3=x*x^2 by ring, show x^5=x*(x^2)^2 by ring]
  have h2 := sq_fit h ht
  exact ((t0_fits.add (t1_fits.mul h ht)).add (t3_fits.mul (h.mul h2 ht) ht)).add
    (t5_fits.mul (h.mul (sq_fit h2 ht) ht) ht)

theorem D_fit (h : Fits t xm x) : Fits t (D xm) (den x) :=
  (m_fits.mul (sq_fit (qv_fit ht h) ht) ht).mul (sq_fit (kv_fit ht h) ht) ht

theorem N_fit (h : Fits t xm x) : Fits t (N xm) (num x) := by
  have k := kv_fit ht h
  have z := qv_fit ht h
  have hh := (m_fits.mul ((E_fit ht h).sub (g_fits.mul k ht)) ht).sub (T_fit ht h)
  have hc := ((two_fit.neg.mul h ht).mul m_fits ht).mul k ht
  have hd := (two_fit.mul ((hb_fit ht).sub ((ha_fit ht).mul h ht)) ht).mul z ht
  have he := ((two_fit.mul h ht).mul m_fits ht).mul k ht
  exact (hh.mul (hc.add hd) ht).add (he.mul (V_fit ht h (wallU_fit ht h) (wallW_fit ht h)) ht)

namespace Sample
variable (s : Sample)
local notation "χ" => X (val s.l) (val s.b) t

theorem fitWall : Fits t s.wall (eval s.k t - K χ) :=
  (exact_fits s.k).sub (kv_fit ht (s.fitX ht))

theorem fitOde : Fits t s.ode
    (Q χ*deriv (eval s.k) t - Chart.m*χ*(val s.b-val s.l)*eval s.k t) := by
  rw [(eval_der s.k t).deriv]
  have hf := s.fitX ht
  have hd := (literal_fits (t:=t) s.b).sub (literal_fits s.l)
  exact ((qv_fit ht hf).mul (exact_fits _) ht).sub
    (((m_fits.mul hf ht).mul hd ht).mul (exact_fits _) ht)

theorem fitU : Fits t s.squareU
    (ChordForm.delta*(eval s.u t)^2 - ((Data.q:ℝ)*(1-Q χ)-1+eval s.k t)) := by
  have h := q_fits.mul (one_fit.sub (qv_fit ht (s.fitX ht))) ht
  exact ((q_fits.sub p_fits).mul (sq_fit (exact_fits s.u) ht) ht).sub
    ((h.sub one_fit).add (exact_fits _))

theorem fitW : Fits t s.squareW
    (ChordForm.delta*(eval s.w t)^2 - (1-(Data.p:ℝ)*(1-Q χ)-eval s.k t)) := by
  have h := p_fits.mul (one_fit.sub (qv_fit ht (s.fitX ht))) ht
  exact ((q_fits.sub p_fits).mul (sq_fit (exact_fits s.w) ht) ht).sub
    ((one_fit.sub h).sub (exact_fits _))

theorem fitDensity :
    Fits t s.density (residual χ (eval s.k t) (eval s.u t) (eval s.w t) (eval s.r t)) := by
  have h := s.fitX ht
  have hd := (((D_fit ht h).mul (exact_fits s.r) ht).sub (N_fit ht h)).mul (exact_fits s.k) ht
  have hk := ((two_fit.mul h ht).mul m_fits ht).mul (sq_fit (kv_fit ht h) ht) ht
  exact hd.add (hk.mul (V_fit ht h (exact_fits s.u) (exact_fits s.w)) ht)

end Sample
end
end MidChord.Check
