import Quartic75.Low.RCInputShort
import Quartic75.Low.RCGeoData
import Quartic75.Low.RCFormulaBase

/-! # Geometry inputs for the ellipse moments -/
namespace EllipseRef
open Quartic75
open Dyadic.Contact (a b)
open Dyadic.ChordForm (wallU wallW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option Elab.async false

private def p := Box.around Input.p 1
private def q := Box.around Input.q 1
private def c := Box.around Input.c 1
private def e := Box.around Input.e 1
private def d := Box.around Input.d 1
private def m := Box.around Input.m 1
private def one := Box.num 1
private def aB := p*(c*c) + q*(e*e)
private def bB := (q-p)*c*e*d
private def kB := one-p*((e*d)*(e*d))-q*((c*d)*(c*d))
private def discB := bB*bB + aB*kB
private def xB (i : Bool) := (bB + (if i then rootBox else -rootBox))/aB
def bigABox := one-one/q
def littleLBox := one-one/p
def uCoordBox (i : Bool) := c*xBox i + e*d
def wCoordBox (i : Bool) := e*xBox i - c*d
private def qB (i : Bool) := one-(xBox i*xBox i)-d*d

private theorem pw : Within p (Data.p : ℝ) := Within.fit _ Input.p_fit
private theorem qw : Within q (Data.q : ℝ) := Within.fit _ Input.q_fit
private theorem cw : Within c (Data.c : ℝ) := Within.fit _ Input.c_fit
private theorem ew : Within e (Data.e : ℝ) := Within.fit _ Input.e_fit
private theorem dw : Within d (Data.d : ℝ) := Within.fit _ Input.d_fit
private theorem mw : Within m Chart.m := Within.fit _ Input.m_fit
private theorem ow : Within one 1 := Within.one

theorem bigAWithin : Within bigABox A := ow.sub (ow.div qw (by decide +kernel))
theorem littleLWithin : Within littleLBox L := ow.sub (ow.div pw (by decide +kernel))
private theorem bigAlo : 0 < bigABox.lo := by decide +kernel
theorem cWithin : Within cBox (L/A) :=
  (littleLWithin.div bigAWithin bigAlo).weaken (by decide +kernel)
theorem aWithin : Within aBox (Chart.m-1) := (mw.sub ow).weaken (by decide +kernel)

private theorem aw : Within aB a := (pw.mul cw.sq).add (qw.mul ew.sq)
private theorem bw : Within bB b := (((qw.sub pw).mul cw).mul ew).mul dw

private theorem kw : Within kB (Dyadic.Contact.K 0) := by
  have he : Dyadic.Contact.K 0 =
      1-(Data.p:ℝ)*(Data.e*Data.d:ℝ)^2 - (Data.q:ℝ)*(Data.c*Data.d:ℝ)^2 := by
    unfold Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W
    ring
  rw [he]
  exact (ow.sub (pw.mul (ew.mul dw).sq)).sub (qw.mul (cw.mul dw).sq)

private theorem rootWithin : Within rootBox (Real.sqrt (b^2+a*Dyadic.Contact.K 0)) := by
  have h : Within discB _ := bw.sq.add (aw.mul kw)
  exact sqrt_within h (by decide +kernel)

theorem xWithin (i : Bool) : Within (xBox i) (epX i) := by
  have hp : 0 < aB.lo := by decide +kernel
  have he : Within (xB i) (epX i) := by
    cases i
    · simp only [epX,Bool.false_eq_true,↓reduceIte,neg_one_mul]
      exact (bw.add rootWithin.neg).div aw hp
    · simp only [epX,↓reduceIte,one_mul]
      exact (bw.add rootWithin).div aw hp
  apply he.weaken
  cases i <;> decide +kernel

theorem uCoordWithin (i : Bool) : Within (uCoordBox i) (wallU (epX i)) := by
  simp only [wallU,Aux.U,mul_neg,sub_neg_eq_add]
  exact (cw.mul (xWithin i)).add (ew.mul dw)

theorem wCoordWithin (i : Bool) : Within (wCoordBox i) (wallW (epX i)) := by
  simp only [wallW,Aux.W,mul_neg,← sub_eq_add_neg]
  exact (ew.mul (xWithin i)).sub (cw.mul dw)

theorem rWithin (i : Bool) : Within (rBox i) (rho i) := by
  have h : Within (qB i) (Dyadic.Contact.Q (epX i)) := by
    rw [Dyadic.Contact.Q,Chart.Q_formula,neg_sq]
    exact (ow.sub (xWithin i).sq).sub dw.sq
  apply (h.div bigAWithin bigAlo).weaken
  cases i <;> decide +kernel

#print axioms rWithin
#print axioms aWithin
#print axioms cWithin
end EllipseRef
