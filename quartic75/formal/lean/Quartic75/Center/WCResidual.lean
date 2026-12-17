import Quartic75.Medium.MCResidual
import Quartic75.Center.WCDensityBase

/-! # Dyadic polynomial enclosures on wall and arc panels -/
namespace WideChord.Check
open MidChord.Poly
open MidChord.Poly.Model hiding p
open MidChord.Check (qv kv one sq arg D N hpoly)
open MidChord.Input (p q m a0 a1 a2 a3 a4 a5)
set_option autoImplicit false

/-- A panel marker may be an exact dyadic coordinate or the value
    of a conic on the wall at such a coordinate. -/
inductive Pt where
  | dy : ℤ → Pt
  | q : ℤ → Pt
  | k : ℤ → Pt
  deriving DecidableEq

def Pt.model : Pt → Model
  | .dy v => literal v
  | .q v => qv (literal v)
  | .k v => kv (literal v)

def width (l r : Pt) : Model := (r.model-l.model)*half
def affine (l r : Pt) : Model :=
  (l.model+r.model)*half + (r.model-l.model)*arg*half

def integral (pr : P) : ℤ := atZ pr 1 - atZ pr (-1)

structure WallData where
  l : Pt
  r : Pt
  prim : P

def WallData.density (s : WallData) : Model :=
  let x := affine s.l s.r
  D x * exactP (diff s.prim) - width s.l s.r * N x

structure ArcData where
  l : Pt
  r : Pt
  ki : Pt
  kf : Pt
  k : P
  u : P
  w : P
  prim : P

namespace ArcData
def ini (s : ArcData) := exactP s.k - s.ki.model
def term (s : ArcData) := exactP s.k - s.kf.model
def ode (s : ArcData) :=
  affine s.l s.r * exactP (diff s.k) + m * width s.l s.r * exactP s.k
def squareU (s : ArcData) :=
  (q-p)*sq (exactP s.u) - (q*(one-affine s.l s.r)-one+exactP s.k)
def squareW (s : ArcData) :=
  (q-p)*sq (exactP s.w) - (one-p*(one-affine s.l s.r)-exactP s.k)
def density (s : ArcData) :=
  let z := affine s.l s.r
  sq z * exactP s.k * exactP (diff s.prim) -
    width s.l s.r * (hpoly a3 a4 a5 z * exactP s.u - hpoly a0 a1 a2 z * exactP s.w)
end ArcData

noncomputable section
open Quartic75 Dyadic
open MidChord.Check (qv_fit kv_fit one_fit sq_fit arg_fit D_fit N_fit hpoly_fit)
open MidChord.Input (p_fits q_fits m_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
variable {t : ℝ}

def Pt.value : Pt → ℝ
  | .dy v => val v
  | .q v => Q (val v)
  | .k v => K (val v)

theorem Pt.fits (x : Pt) (ht : |t| ≤ 1) : Fits t x.model x.value := by
  cases x with
  | dy v => exact literal_fits v
  | q v => exact qv_fit ht (literal_fits v)
  | k v => exact kv_fit ht (literal_fits v)

theorem width_fits (l r : Pt) (ht : |t| ≤ 1) :
    Fits t (width l r) (d l.value r.value) := by
  unfold d
  rw [div_eq_mul_inv]
  have hh : Fits t half 2⁻¹ := by simpa only [one_div] using half_fits (t := t)
  exact ((r.fits ht).sub (l.fits ht)).mul hh ht

theorem affine_fits (l r : Pt) (ht : |t| ≤ 1) :
    Fits t (affine l r) (X l.value r.value t) := by
  have hl := l.fits ht
  have hr := r.fits ht
  unfold X
  simp only [div_eq_mul_inv]
  have hh : Fits t half 2⁻¹ := by simpa only [one_div] using half_fits (t := t)
  exact ((hl.add hr).mul hh ht).add (((hr.sub hl).mul arg_fit ht).mul hh ht)

theorem int_eq (pr : P) :
    (∫ t in (-1:ℝ)..1, eval (diff pr) t) = val (integral pr) := by
  have hi : (∫ t in (-1:ℝ)..1, eval (diff pr) t) = eval pr 1 - eval pr (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => eval_der pr t) ((Model.continuous _).intervalIntegrable _ _)
  have h₁ := atZ_ev pr 1
  have h₂ := atZ_ev pr (-1)
  simp only [Int.cast_neg,Int.cast_one] at h₁ h₂
  rw [hi,eval,eval,h₁,h₂,val,integral,Int.cast_sub,sub_div]

theorem WallData.fitDensity (s : WallData) (ht : |t| ≤ 1) :
    Fits t s.density
      (den (X s.l.value s.r.value t)*eval (diff s.prim) t -
        d s.l.value s.r.value*num (X s.l.value s.r.value t)) := by
  have h := affine_fits s.l s.r ht
  exact ((D_fit ht h).mul (exact_fits _) ht).sub ((width_fits s.l s.r ht).mul (N_fit ht h) ht)

namespace ArcData
variable (s : ArcData) (ht : |t| ≤ 1)
local notation "z" => X s.l.value s.r.value t
local notation "Δ" => d s.l.value s.r.value
include ht

theorem fitIni : Fits t s.ini (eval s.k t - s.ki.value) :=
  (exact_fits s.k).sub (s.ki.fits ht)

theorem fitTerm : Fits t s.term (eval s.k t - s.kf.value) :=
  (exact_fits s.k).sub (s.kf.fits ht)

theorem fitOde : Fits t s.ode (z*deriv (eval s.k) t + Chart.m*Δ*eval s.k t) := by
  rw [(eval_der s.k t).deriv]
  exact ((affine_fits s.l s.r ht).mul (exact_fits _) ht).add
    ((m_fits.mul (width_fits s.l s.r ht) ht).mul (exact_fits _) ht)

theorem fitU : Fits t s.squareU
    (ChordForm.delta*(eval s.u t)^2 - ((Data.q:ℝ)*(1-z)-1+eval s.k t)) := by
  have h := q_fits.mul (one_fit.sub (affine_fits s.l s.r ht)) ht
  exact ((q_fits.sub p_fits).mul (sq_fit (exact_fits s.u) ht) ht).sub
    ((h.sub one_fit).add (exact_fits _))

theorem fitW : Fits t s.squareW
    (ChordForm.delta*(eval s.w t)^2 - (1-(Data.p:ℝ)*(1-z)-eval s.k t)) := by
  have h := p_fits.mul (one_fit.sub (affine_fits s.l s.r ht)) ht
  exact ((q_fits.sub p_fits).mul (sq_fit (exact_fits s.w) ht) ht).sub
    ((one_fit.sub h).sub (exact_fits _))

theorem fitDensity : Fits t s.density
    (z^2*eval s.k t*eval (diff s.prim) t -
      Δ*(ChordForm.H₂ z*eval s.u t - ChordForm.H₁ z*eval s.w t)) := by
  have h := affine_fits s.l s.r ht
  have hu := (hpoly_fit ht a3_fits a4_fits a5_fits h).mul (exact_fits s.u) ht
  have hw := (hpoly_fit ht a0_fits a1_fits a2_fits h).mul (exact_fits s.w) ht
  exact (((sq_fit h ht).mul (exact_fits s.k) ht).mul (exact_fits _) ht).sub
    ((width_fits s.l s.r ht).mul (hu.sub hw) ht)

end ArcData
end
end WideChord.Check
