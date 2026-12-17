import Quartic75.Exterior.ARShiftBase

/-! # Bounds on the two inner endpoint corrections -/
namespace RingChord
open Quartic75 LowChord.Bounds
open LowChord (push load ratio)
open Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {j : Bool} {F t : ℝ}

namespace Inner
def KI := intI (-1) 1 (10^20)
def RI := intI 999 1001 1000
def factorI (t a b c d : Box) :=
  let z := subI (QI t) (divI KI d)
  ((QI t).mul RI).mul (((a.add (b.mul z)).add (c.mul (sqI z))).add ((betaI c).mul (sqI z)))
def pushI (t : Box) :=
  let v := (((subI mI (numI 1)).mul (QdI t)).mul (coreI t)).add ((QI t).mul (coredI t))
  subI (v.add ((factorI t a3I a4I a5I qI).mul cI)) ((factorI t a0I a1I a2I pI).mul eI)
def loadI (t : Box) := ((sqI (QI t)).mul (KdI t)).add (((mI.mul (QdI t)).mul (QI t)).mul KI)

theorem KF (h : t ∈ strip j) : Fit KI (K t) := intF _ _ _ (by norm_num)
  (by push_cast; constructor <;> linarith only [(abs_le.mp (strip_K h)).1,(abs_le.mp (strip_K h)).2])
theorem RF (h : t ∈ strip j) (i : Bool) : Fit RI (ratio i t) :=
  intF _ _ _ (by norm_num) (by push_cast; exact ratio_range h i)

theorem pushF (ht : t ∈ strip j) : Fit (pushI (stripI j)) (push t) := by
  have h := stripF ht
  have hu := (QF h).sub ((KF ht).div qF (by decide +kernel))
  have hw := (QF h).sub ((KF ht).div pF (by decide +kernel))
  have u := ((QF h).mul (RF ht true)).mul
    (((a3F.add (a4F.mul hu)).add (a5F.mul hu.sq)).add (betat.mul hu.sq))
  have w := ((QF h).mul (RF ht false)).mul
    (((a0F.add (a1F.mul hw)).add (a2F.mul hw.sq)).add (betaf.mul hw.sq))
  have v := (((mF.sub oneF).mul (QdF h)).mul (coreF h)).add ((QF h).mul (coredF h))
  exact (v.add (u.mul cF)).sub (w.mul eF)

theorem loadF (ht : t ∈ strip j) : Fit (loadI (stripI j)) (load t) := by
  have h := stripF ht
  exact ((QF h).sq.mul (KdF h)).add (((mF.mul (QdF h)).mul (QF h)).mul (KF ht))

end Inner

theorem shift_bounds (hf : F ∈ band) :
    148/10 ≤ shift true F - shift false F ∧ shift true F - shift false F ≤ 164/10 := by
  obtain ⟨u,hu,hu'⟩ := shift_mean hf false
  obtain ⟨v,hv,hv'⟩ := shift_mean hf true
  have ha := Inner.loadF hu
  have hb := (Inner.loadF hv).neg
  have hp : 0 < (Inner.loadI (stripI false)).lo := by decide +kernel
  have hq : 0 < (Inner.loadI (stripI true)).neg.lo := by decide +kernel
  have he : shift false F = push u / load u := (eq_div_iff (ha.pos hp).ne').mpr hu'
  have he' : shift true F = -push v / -load v :=
    (eq_div_iff (hb.pos hq).ne').mpr (by rw [mul_neg,hv'])
  rw [he,he']
  have h := (((Inner.pushF hv).neg.div hb hq).sub ((Inner.pushF hu).div ha hp)).range 148 164 10
    (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

theorem slope_bounds (hf : F ∈ band) :
    17 ≤ shift true F - shift false F + diff true (fun t => (Data.g:ℝ)/Q t) F ∧
    shift true F - shift false F + diff true (fun t => (Data.g:ℝ)/Q t) F ≤ 20 := by
  have h₁ := gF.div (QF (stripF (mem_strip hf true))) (by decide +kernel)
  have h₂ := gF.div (QF (stripF (mem_strip hf false))) (by decide +kernel)
  have h := (h₁.sub h₂).range 28 30 10 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2,(shift_bounds hf).1,(shift_bounds hf).2]

#print axioms shift_bounds
#print axioms slope_bounds
end
end RingChord
