import Quartic77.Exterior.WallBoxes
import Quartic77.Macro.LOShiftBase

/-! # Enclosing the endpoint displacement after cancelling the common power -/
namespace Low77
open Quartic77.Fixed
open _root_.Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {j : Bool} {F t : ℝ}

namespace Bounds
def KI := intI 0 1 (10^14)
def RI := intI 999 1000 1000
def STI (t : Box) := ((t0I.add (t1I.mul t)).add (t3I.mul (powI t 3))).add (t5I.mul (powI t 5))
def STdI (t : Box) := (t1I.add (((numI 3).mul t3I).mul (sqI t))).add
  (((numI 5).mul t5I).mul (powI t 4))
def betaI (v : Box) := divI v ((numI 2).mul (mI.add (numI 1)))
def BI (t : Box) := subI ((XI false t).mul (betaI a2I)) ((XI true t).mul (betaI a5I))
def coreI (t : Box) := (divI (STI t) mI).add ((BI t).mul (sqI (QI t)))
def coredI (t : Box) :=
  ((divI (STdI t) mI).add
    ((subI (eI.mul (betaI a2I)) (cI.mul (betaI a5I))).mul (sqI (QI t)))).add
    ((BI t).mul (((numI 2).mul (QI t)).mul (QdI t)))
def factorI (t a b c d : Box) :=
  let z := subI (QI t) (divI KI d)
  ((QI t).mul RI).mul (((a.add (b.mul z)).add (c.mul (sqI z))).add ((betaI c).mul (sqI z)))
def pushI (t : Box) :=
  let v := (((subI mI (numI 1)).mul (QdI t)).mul (coreI t)).add ((QI t).mul (coredI t))
  subI (v.add ((factorI t a3I a4I a5I qI).mul cI)) ((factorI t a0I a1I a2I pI).mul eI)
def loadI (t : Box) := ((sqI (QI t)).mul (KdI t)).add (((mI.mul (QdI t)).mul (QI t)).mul KI)

variable {v : Box}
theorem STF (h : Fit v t) : Fit (STI v) (Aux.T t) :=
  ((t0F.add (t1F.mul h)).add (t3F.mul (h.pow 3))).add (t5F.mul (h.pow 5))
theorem STdF (h : Fit v t) : Fit (STdI v) (T' t) :=
  (t1F.add ((threeF.mul t3F).mul h.sq)).add ((fiveF.mul t5F).mul (h.pow 4))

theorem mb : 0 < mI.lo := by decide +kernel
theorem betaf : Fit (betaI a2I) (beta false) :=
  a2F.div (twoF.mul (mF.add oneF)) (by decide +kernel)
theorem betat : Fit (betaI a5I) (beta true) :=
  a5F.div (twoF.mul (mF.add oneF)) (by decide +kernel)

theorem coreF (h : Fit v t) : Fit (coreI v) (core t) :=
  ((STF h).div mF mb).add ((((XF false h).mul betaf).sub ((XF true h).mul betat)).mul (QF h).sq)
theorem coredF (h : Fit v t) : Fit (coredI v) (core' t) :=
  (((STdF h).div mF mb).add (((eF.mul betaf).sub (cF.mul betat)).mul (QF h).sq)).add
    ((((XF false h).mul betaf).sub ((XF true h).mul betat)).mul ((twoF.mul (QF h)).mul (QdF h)))

theorem KF (h : t ∈ strip j) : Fit KI (K t) := intF 0 1 (10^14) (by norm_num)
  (by simpa only [Int.cast_zero,Int.cast_one,zero_div,Int.cast_ofNat,Int.cast_pow] using strip_K h)
theorem RF (h : t ∈ strip j) (i : Bool) : Fit RI (ratio i t) :=
  intF 999 1000 1000 (by norm_num) (by
    push_cast; constructor <;> linarith only [(ratio_range h i).1,(ratio_range h i).2])

theorem pushF (ht : t ∈ strip j) : Fit (pushI (stripI j)) (push t) := by
  have h := stripF (strip_loc ht)
  have hu := (QF h).sub ((KF ht).div qF (by decide +kernel))
  have hw := (QF h).sub ((KF ht).div pF (by decide +kernel))
  have u := ((QF h).mul (RF ht true)).mul
    (((a3F.add (a4F.mul hu)).add (a5F.mul hu.sq)).add (betat.mul hu.sq))
  have w := ((QF h).mul (RF ht false)).mul
    (((a0F.add (a1F.mul hw)).add (a2F.mul hw.sq)).add (betaf.mul hw.sq))
  have v := (((mF.sub oneF).mul (QdF h)).mul (coreF h)).add ((QF h).mul (coredF h))
  exact (v.add (u.mul cF)).sub (w.mul eF)

theorem loadF (ht : t ∈ strip j) : Fit (loadI (stripI j)) (load t) := by
  have h := stripF (strip_loc ht)
  exact ((QF h).sq.mul (KdF h)).add (((mF.mul (QdF h)).mul (QF h)).mul (KF ht))

theorem Fit.pos {x : ℝ} (h : Fit v x) (hp : 0 < v.lo) : 0 < x :=
  pos_of_mul_pos_right ((Int.cast_pos.mpr hp).trans_le h.1) _root_.Dyadic.S_pos.le
end Bounds

open Bounds
theorem shift_bounds (hf : Low F) :
    575/10 ≤ shift true F - shift false F ∧ shift true F - shift false F ≤ 605/10 := by
  obtain ⟨u,hu,hu'⟩ := hf.shift_mean false
  obtain ⟨v,hv,hv'⟩ := hf.shift_mean true
  have ha := loadF hu
  have hb := (loadF hv).neg
  have hp : 0 < (loadI (stripI false)).lo := by decide +kernel
  have hq : 0 < (loadI (stripI true)).neg.lo := by decide +kernel
  have he : shift false F = push u / load u := (eq_div_iff (ha.pos hp).ne').mpr hu'
  have he' : shift true F = -push v / -load v :=
    (eq_div_iff (hb.pos hq).ne').mpr (by rw [mul_neg,hv'])
  rw [he,he']
  have h := (((pushF hv).neg.div hb hq).sub ((pushF hu).div ha hp)).range 575 605 10
    (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

theorem slope_bounds (hf : Low F) :
    64 ≤ shift true F - shift false F + diff (fun t => (Data.g:ℝ)/Q t) F ∧
    shift true F - shift false F + diff (fun t => (Data.g:ℝ)/Q t) F ≤ 69 := by
  have h₁ := gF.div (QF (stripF (strip_loc (hf.mem true)))) (by decide +kernel)
  have h₂ := gF.div (QF (stripF (strip_loc (hf.mem false)))) (by decide +kernel)
  have h := (h₁.sub h₂).range 70 80 10 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2,(shift_bounds hf).1,(shift_bounds hf).2]

end
end Low77
