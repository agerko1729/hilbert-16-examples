import Quartic77.Upper.Exterior.SlopeData

/-! # Arithmetic on the conic and pressure coefficients -/
namespace Lower77.Coeff
open Quartic77.Fixed Quartic77.Fixed.Dyadic Quartic77.Packed
open Low77.Fractions (sl sr y0 y1 y2 y3 y4)
set_option autoImplicit false
variable {g : Grid} {x y z u v : ℝ} {i : Bool} {a b c₀ : Code g}

def cM (g : Grid) := unit g 2789
def cOne (g : Grid) := unit g 1
def cTwo (g : Grid) := unit g 2
def cDelta (g : Grid) := cq g-cp g
def cQ (a : Code g) := cZ0 g-a*a
def cK (a : Code g) := cK0 g+cK1 g*a-cK2 g*(a*a)
def cGap (a : Code g) := cq g*(cOne g-a)-cOne g
def cE (i : Bool) (a : Code g) := if i then cu0 g+cu1 g*a+cu2 g*(a*a)
  else cw0 g+cw1 g*a+cw2 g*(a*a)
def cN (a : Code g) := cn0 g+a*(cn1 g+a*(cn2 g+a*(cn3 g+a*cn4 g)))
def cBlend (a b c : Code g) := a+(b-a)*c
def cSigma (g : Grid) := (cOne g-varV g).half

theorem fM : Fits u v (cM g) Chart.m := by
  rw [Chart.m_eq]; simpa only [Int.cast_ofNat,cM] using Fits.unit g 2789 u v

theorem fOne : Fits u v (cOne g) 1 := by
  simpa only [Int.cast_one,cOne] using Fits.unit g 1 u v

theorem fTwo : Fits u v (cTwo g) 2 := by
  simpa only [Int.cast_ofNat,cTwo] using Fits.unit g 2 u v

theorem fDelta : Fits u v (cDelta g) delta := fq.sub fp
theorem fSigma : Fits u v (cSigma g) (Flow.sigma v) := (fOne.sub (Fits.varV _ _ _)).half

variable (hu : |u| ≤ 1) (hv : |v| ≤ 1)
include hu hv

theorem fQ (h : Fits u v a x) : Fits u v (cQ a) (Q x) := by
  rw [Q_poly]; exact fZ0.sub (h.sq hu hv)

theorem fK (h : Fits u v a x) : Fits u v (cK a) (K x) := by
  rw [Low77.K_eq]
  exact (fK0.add (fK1.mul h hu hv)).sub (fK2.mul (h.sq hu hv) hu hv)

theorem fGap (h : Fits u v a x) : Fits u v (cGap a) (PK77.Move.gap x) :=
  (fq.mul (fOne.sub h) hu hv).sub fOne

theorem fE (i : Bool) (h : Fits u v a x) : Fits u v (cE i a) (E i x) := by
  cases i
  · exact (fw0.add (fw1.mul h hu hv)).add (fw2.mul (h.sq hu hv) hu hv)
  · exact (fu0.add (fu1.mul h hu hv)).add (fu2.mul (h.sq hu hv) hu hv)

theorem fN (h : Fits u v a x) : Fits u v (cN a) (N x) :=
  fn0.add (h.mul (fn1.add (h.mul (fn2.add (h.mul (fn3.add (h.mul fn4 hu hv)) hu hv)) hu hv)) hu hv)

theorem fBlend (ha : Fits u v a x) (hb : Fits u v b y) (hc : Fits u v c₀ z) :
    Fits u v (cBlend a b c₀) (Flow.blend x y z) :=
  ha.add ((hb.sub ha).mul hc hu hv)

end Lower77.Coeff
