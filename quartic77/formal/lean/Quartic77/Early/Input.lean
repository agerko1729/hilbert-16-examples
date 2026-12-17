import Quartic77.Model.Data
import Quartic77.Exterior.WallBoxes
import Quartic75.Center.WCPackedBase

/-! # Tight dyadic enclosures for the polynomial integration checks -/
namespace Mid77.Input
open Quartic77.Fixed
open Quartic77.Chord (Slot center digits M enclosed Mreal)
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false

def key (i : Slot) := S*digits i / M
def slot (i : Slot) : Model := ⟨[key i],2⟩

theorem key_fits (i : Slot) : |(S:ℝ)*(center i:ℝ) - key i| ≤ 2 := by
  have hb : 2*(S:ℝ) ≤ M := by
    exact_mod_cast (show 2*S ≤ M by decide +kernel)
  have hu := mul_le_mul_of_nonneg_left (enclosed i) Sp.le
  have hv : |(S:ℝ)*(center i:ℝ) - (↑(S*digits i):ℝ)/M| ≤ 1 := by
    have hm := Mreal.ne'
    rw [Int.cast_mul,show (S:ℝ)*(center i:ℝ) - (S:ℝ)*digits i/M =
      (S:ℝ)*((M:ℝ)*(center i:ℝ)-(digits i:ℝ))/(M:ℝ) by field_simp,
      abs_div,abs_mul,abs_sub_comm,abs_of_pos Sp,abs_of_pos Mreal,div_le_one Mreal]
    linarith only [hu,hb]
  obtain ⟨hl,hr⟩ := Quartic77.Chord.Row.ediv_bounds (S*digits i) M (by decide +kernel)
  rw [abs_le] at hv ⊢
  unfold key
  constructor <;> linarith only [hl,hr,hv.1,hv.2]

variable {t : ℝ}
theorem slot_fits (i : Slot) : Fits t (slot i) (center i:ℝ) := by
  simpa only [slot,Fits,ev,mul_zero,add_zero,Int.cast_ofNat] using key_fits i

def p := slot .p
theorem p_fits : Fits t p (Data.p:ℝ) := slot_fits .p

def q := slot .q
theorem q_fits : Fits t q (Data.q:ℝ) := slot_fits .q

def c := slot .c
theorem c_fits : Fits t c (Data.c:ℝ) := slot_fits .c

def e := slot .e
theorem e_fits : Fits t e (Data.e:ℝ) := slot_fits .e

def a0 := slot .a0
theorem a0_fits : Fits t a0 (Data.a0:ℝ) := slot_fits .a0

def a1 := slot .a1
theorem a1_fits : Fits t a1 (Data.a1:ℝ) := slot_fits .a1

def a3 := slot .a3
theorem a3_fits : Fits t a3 (Data.a3:ℝ) := slot_fits .a3

def a4 := slot .a4
theorem a4_fits : Fits t a4 (Data.a4:ℝ) := slot_fits .a4

def a5 := slot .a5
theorem a5_fits : Fits t a5 (Data.a5:ℝ) := slot_fits .a5

def g := slot .g
theorem g_fits : Fits t g (Data.g:ℝ) := slot_fits .g

def t0 := slot .t0
theorem t0_fits : Fits t t0 (Data.t0:ℝ) := slot_fits .t0

def t1 := slot .t1
theorem t1_fits : Fits t t1 (Data.t1:ℝ) := slot_fits .t1

def t3 := slot .t3
theorem t3_fits : Fits t t3 (Data.t3:ℝ) := slot_fits .t3

def t5 := slot .t5
theorem t5_fits : Fits t t5 (Data.t5:ℝ) := slot_fits .t5

def m := unit 2789
theorem m_fits : Fits t m Chart.m := by
  simpa only [Chart.m_eq,Int.cast_ofNat,m] using unit_fits (t:=t) 2789

def a2 := unit 1
theorem a2_fits : Fits t a2 (Data.a2:ℝ) := by
  change Fits _ _ (↑(1:ℚ):ℝ)
  simpa only [Rat.cast_one,Int.cast_one,a2] using unit_fits (t:=t) 1

def d := -(slot .y)
theorem d_fits : Fits t d (Data.d:ℝ) := by
  have h := (slot_fits (t:=t) .y).neg
  change Fits _ _ (-(↑(-Data.d):ℝ)) at h
  rw [Rat.cast_neg,neg_neg] at h
  exact h

end Mid77.Input

namespace Fine77
open Quartic77.Fixed Low77
open _root_.Dyadic (Box)
export Low77.Bounds (Fit numI intI subI divI sqI powI numF oneF twoF threeF fiveF intF)

def slotI (i : Quartic77.Chord.Slot) : Box := ⟨Mid77.Input.key i - 2,Mid77.Input.key i + 2⟩

theorem slotF (i : Quartic77.Chord.Slot) : Fit (slotI i) (Quartic77.Chord.center i:ℝ) := by
  have he := abs_le.mp (Mid77.Input.key_fits i)
  unfold Fit _root_.Dyadic.Within slotI
  change (↑(Mid77.Input.key i-2):ℝ) ≤ (MidChord.Poly.S:ℝ)*_ ∧
    (MidChord.Poly.S:ℝ)*_ ≤ (↑(Mid77.Input.key i+2):ℝ)
  push_cast
  constructor <;> linarith only [he.1,he.2]

def pI := slotI .p
theorem pF : Fit pI (Data.p:ℝ) := slotF .p

def qI := slotI .q
theorem qF : Fit qI (Data.q:ℝ) := slotF .q

def cI := slotI .c
theorem cF : Fit cI (Data.c:ℝ) := slotF .c

def eI := slotI .e
theorem eF : Fit eI (Data.e:ℝ) := slotF .e

def a0I := slotI .a0
theorem a0F : Fit a0I (Data.a0:ℝ) := slotF .a0

def a1I := slotI .a1
theorem a1F : Fit a1I (Data.a1:ℝ) := slotF .a1

def a3I := slotI .a3
theorem a3F : Fit a3I (Data.a3:ℝ) := slotF .a3

def a4I := slotI .a4
theorem a4F : Fit a4I (Data.a4:ℝ) := slotF .a4

def a5I := slotI .a5
theorem a5F : Fit a5I (Data.a5:ℝ) := slotF .a5

def gI := slotI .g
theorem gF : Fit gI (Data.g:ℝ) := slotF .g

def t0I := slotI .t0
theorem t0F : Fit t0I (Data.t0:ℝ) := slotF .t0

def t1I := slotI .t1
theorem t1F : Fit t1I (Data.t1:ℝ) := slotF .t1

def t3I := slotI .t3
theorem t3F : Fit t3I (Data.t3:ℝ) := slotF .t3

def t5I := slotI .t5
theorem t5F : Fit t5I (Data.t5:ℝ) := slotF .t5

def mI := numI 2789
theorem mF : Fit mI Chart.m := by simpa only [mI,Chart.m_eq,Int.cast_ofNat] using numF 2789

def a2I := numI 1
theorem a2F : Fit a2I (Data.a2:ℝ) := by
  change Fit _ (↑(1:ℚ):ℝ)
  rw [Rat.cast_one]
  exact oneF

def dI := (slotI .y).neg
theorem dF : Fit dI (Data.d:ℝ) := by
  have h := (slotF .y).neg
  change Fit _ (-(↑(-Data.d):ℝ)) at h
  rw [Rat.cast_neg,neg_neg] at h
  exact h

def aI := (pI.mul (sqI cI)).add (qI.mul (sqI eI))
def bI := (((subI qI pI).mul cI).mul eI).mul dI
def k0I := subI (subI (numI 1) (pI.mul (sqI (eI.mul dI)))) (qI.mul (sqI (cI.mul dI)))
def QI (t : Box) := subI (subI (numI 1) (sqI dI)) (sqI t)
def KdI (t : Box) := (numI 2).mul (subI bI (aI.mul t))
def QdI (t : Box) := (numI 2).neg.mul t
def XI (i : Bool) (t : Box) := if i then (cI.mul t).add (eI.mul dI) else subI (eI.mul t) (cI.mul dI)

theorem aF : Fit aI Quartic77.Fixed.Dyadic.Contact.a := (pF.mul cF.sq).add (qF.mul eF.sq)
theorem bF : Fit bI Quartic77.Fixed.Dyadic.Contact.b := (((qF.sub pF).mul cF).mul eF).mul dF
theorem k0F : Fit k0I (K 0) := by
  rw [show K 0 = 1-(Data.p:ℝ)*((Data.e:ℝ)*Data.d)^2-(Data.q:ℝ)*((Data.c:ℝ)*Data.d)^2 by
    unfold K Quartic77.Fixed.Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W; ring]
  exact (oneF.sub (pF.mul (eF.mul dF).sq)).sub (qF.mul (cF.mul dF).sq)

variable {z : Box} {s : ℝ}
theorem QF (h : Fit z s) : Fit (QI z) (Q s) := by
  rw [Q_eq]
  exact (oneF.sub dF.sq).sub h.sq
theorem KdF (h : Fit z s) : Fit (KdI z) (K' s) := twoF.mul (bF.sub (aF.mul h))
theorem QdF (h : Fit z s) : Fit (QdI z) (Q' s) := twoF.neg.mul h
theorem XF (i : Bool) (h : Fit z s) : Fit (XI i z) (X i s) := by
  cases i
  · rw [show X false s = (Data.e:ℝ)*s-(Data.c:ℝ)*Data.d by
      change _ * s + _ * _ = _; ring]
    exact (eF.mul h).sub (cF.mul dF)
  · rw [show X true s = (Data.c:ℝ)*s+(Data.e:ℝ)*Data.d by
      change _ * s - _ * _ = _; ring]
    exact (cF.mul h).add (eF.mul dF)


end Fine77
