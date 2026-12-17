import Quartic77.Upper.Low.Basic
import Quartic77.Upper.Exterior.Maxima

/-! # Locating all four wall contacts -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (epX ep_left ep_right K_split a_range)
open Low77.Fine
open Quartic77.Fixed.Dyadic.Contact (height)
noncomputable section
set_option autoImplicit false
variable {F x y : ℝ} {j : Bool}

def side (j : Bool) (x : ℝ) := if j then 0 < x else x < 0

theorem beyond (h : K x < 0) (hs : side j x) : if j then epX j < x else x < epX j := by
  cases j
  · exact neg_mark hs h
  · change 0 < x at hs
    rw [K_split] at h
    have hp := mul_pos Quartic77.Fixed.Dyadic.Contact.a_pos (sub_pos.mpr
      (show epX false < x by linarith only [ep_left.2,hs]))
    exact sub_neg.mp (neg_of_mul_neg_right h hp.le)

theorem dist_le (h : K x < 0) (hs : side j x) : 2*|x-epX j| ≤ -K x := by
  have hp : (2:ℝ) ≤ Quartic77.Fixed.Dyadic.Contact.a := by linarith only [a_range.1]
  have hu := beyond h hs
  rw [K_split]
  cases j
  · change x < epX false at hu
    have hw : 1 ≤ epX true-x := by linarith only [ep_right.1,ep_left.2,hu]
    rw [abs_of_nonpos (sub_nonpos.mpr hu.le)]
    have ha := mul_le_mul hp hw (by norm_num) Quartic77.Fixed.Dyadic.Contact.a_pos.le
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu.le)]
  · change epX true < x at hu
    have hw : 1 ≤ x-epX false := by linarith only [ep_right.1,ep_left.2,hu]
    rw [abs_of_nonneg (sub_nonneg.mpr hu.le)]
    have ha := mul_le_mul hp hw (by norm_num) Quartic77.Fixed.Dyadic.Contact.a_pos.le
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu.le)]

def nearby (j : Bool) (x : ℝ) := |x-epX j| ≤ 1/10^20
def remote (j : Bool) (x : ℝ) :=
  if j then x ∈ Icc (933/1000) (960/1000) else x ∈ Icc (-960/1000) (-933/1000)

theorem nearby_of (h : Hit F x) (hf : Domain F) (hs : side j x) (hq : 49/1000 ≤ Q x) :
    nearby j x := by
  unfold nearby
  linarith only [dist_le h.neg hs,h.inner hf hq]

theorem remote_of (h : Hit F x) (hs : side j x) (hq : Q x ≤ 49/1000) : remote j x := by
  have hh := h.pos
  rw [Low77.Fractions.Qpoly] at hh hq
  have hp := (QF (numF 0)).range 91960 92100 (10^5) (by decide +kernel)
  push_cast at hp
  rw [Low77.Fractions.Qpoly] at hp
  cases j <;> simp only [side,remote,Bool.false_eq_true,if_false,if_true] at hs ⊢ <;>
    constructor <;> nlinarith only [hh,hq,hp.1,hp.2,hs]

def nearI (j : Bool) := (EI j).add (intI (-1) 1 (10^20))
def farI (j : Bool) := if j then intI 933 960 1000 else intI (-960) (-933) 1000

theorem nearby.fit (h : nearby j x) : Fit (nearI j) x := by
  have ht := intF (-1) 1 (10^20) (x:=x-epX j) (by norm_num) (by
    push_cast;constructor <;>linarith only [(abs_le.mp h).1,(abs_le.mp h).2])
  have he := (EF j).add ht
  rwa [add_sub_cancel] at he

theorem remote.fit (h : remote j x) : Fit (farI j) x := by
  cases j
  · exact intF (-960) (-933) 1000 (by norm_num) (by push_cast;exact h)
  · exact intF 933 960 1000 (by norm_num) (by push_cast;exact h)

theorem den_nonzero {w : _root_.Dyadic.Box} (hx : Fit w x)
    (hd : let z := ((QI w).mul (KdI w)).add ((mI.mul (KI w)).mul (QdI w))
       0 < z.lo ∨ z.hi < 0) : PK77.den x ≠ 0 := by
  have hp := ((QF hx).mul (KdF hx)).add ((mF.mul (KF hx)).mul (QdF hx))
  rcases hd with ht|ht
  · exact (hp.pos ht).ne'
  · have hm := hp.neg.pos (neg_pos.mpr ht)
    exact (neg_pos.mp hm).ne

theorem nearby.den (h : nearby j x) : PK77.den x ≠ 0 :=
  den_nonzero h.fit (by cases j <;>decide +kernel)

theorem remote.den (h : remote j x) : PK77.den x ≠ 0 :=
  den_nonzero h.fit (by cases j <;>decide +kernel)

end
end Lower77.Low
