import Quartic77.Exterior.WallBoxes
import Quartic77.LogCheck

/- Adapted from Quartic75.Low.LOWallBox and LOWall. -/

/-! # Dyadic enclosures for the coefficients of the wall primitive -/
namespace Low77.Fractions.Bound
open Bounds
open Dyadic (Box)
set_option autoImplicit false
set_option maxRecDepth 8192

def Z0I := QI (numI 0)
theorem Z0F : Fit Z0I Z0 := QF (by simpa only [Int.cast_zero] using numF 0)
def rootI := intI (958998449768) (958998449788) (10^12)
theorem rootF : Fit rootI root := Z0F.sqrt rootI (by decide +kernel)

def v0I := (subI (subI (subI (eI.mul a0I) (cI.mul a3I)) (((numI 2).mul gI).mul bI)) (divI t1I mI))
theorem v0F : Fit v0I v0 :=
  ((((eF.mul a0F).sub (cF.mul a3F)).sub ((twoF.mul gF).mul bF)).sub (t1F.div mF (by decide +kernel)))

def v1I := (((numI 2).mul gI).mul aI)
theorem v1F : Fit v1I v1 :=
  ((twoF.mul gF).mul aF)

def v2I := (divI (((numI 3)).neg.mul t3I) mI)
theorem v2F : Fit v2I v2 :=
  (((threeF).neg.mul t3F).div mF (by decide +kernel))

def v4I := (divI (((numI 5)).neg.mul t5I) mI)
theorem v4F : Fit v4I v4 :=
  (((fiveF).neg.mul t5F).div mF (by decide +kernel))

def b0I := ((subI (eI.mul a1I) (cI.mul a4I)).add ((subI (eI.mul a2I) (cI.mul a5I)).mul Z0I))
theorem b0F : Fit b0I b0 :=
  (((eF.mul a1F).sub (cF.mul a4F)).add (((eF.mul a2F).sub (cF.mul a5F)).mul Z0F))

def b1I := ((dI).neg.mul ((cI.mul a2I).add (eI.mul a5I)))
theorem b1F : Fit b1I b1 :=
  ((dF).neg.mul ((cF.mul a2F).add (eF.mul a5F)))

def bnI := ((numI 2).mul (subI (numI 1) (divI (numI 1) mI)))
theorem bnF : Fit bnI bn :=
  (twoF.mul (oneF.sub (oneF.div mF (by decide +kernel))))

def n0I := ((v0I.mul Z0I).add (b0I.mul (sqI Z0I)))
theorem n0F : Fit n0I n0 :=
  ((v0F.mul Z0F).add (b0F.mul Z0F.sq))

def n1I := (((v1I.mul Z0I).add (b1I.mul (sqI Z0I))).add (bnI.mul t0I))
theorem n1F : Fit n1I n1 :=
  (((v1F.mul Z0F).add (b1F.mul Z0F.sq)).add (bnF.mul t0F))

def n2I := ((subI (subI (v2I.mul Z0I) v0I) (((numI 2).mul b0I).mul Z0I)).add (bnI.mul t1I))
theorem n2F : Fit n2I n2 :=
  ((((v2F.mul Z0F).sub v0F).sub ((twoF.mul b0F).mul Z0F)).add (bnF.mul t1F))

def n3I := (subI (v1I).neg (((numI 2).mul b1I).mul Z0I))
theorem n3F : Fit n3I n3 :=
  ((v1F).neg.sub ((twoF.mul b1F).mul Z0F))

def n4I := (((subI (v4I.mul Z0I) v2I).add b0I).add (bnI.mul t3I))
theorem n4F : Fit n4I n4 :=
  ((((v4F.mul Z0F).sub v2F).add b0F).add (bnF.mul t3F))

def n5I := b1I
theorem n5F : Fit n5I n5 :=
  b1F

def n6I := ((v4I).neg.add (bnI.mul t5I))
theorem n6F : Fit n6I n6 :=
  ((v4F).neg.add (bnF.mul t5F))

def NI (v : Box) := (n0I.add (v.mul (n1I.add (v.mul (n2I.add (v.mul (n3I.add (v.mul (n4I.add (v.mul (n5I.add (v.mul n6I))))))))))))
theorem NF {v : Box} {t : ℝ} (h : Fit v t) : Fit (NI v) (N t) :=
  (n0F.add (h.mul (n1F.add (h.mul (n2F.add (h.mul (n3F.add (h.mul (n4F.add (h.mul (n5F.add (h.mul n6F))))))))))))

def slI := intI (54915591) (54915611) (10^8)
theorem slF : Fit slI sl := by
  have h := ((NF (EF false)).div ((aF.mul ((EF true).sub (EF false))).mul (QF (EF false)).sq) (by decide +kernel))
  exact h.mono slI (by decide +kernel)

def srI := intI (-6605669079) (-6605669059) (10^8)
theorem srF : Fit srI sr := by
  have h := (((NF (EF true))).neg.div ((aF.mul ((EF true).sub (EF false))).mul (QF (EF true)).sq) (by decide +kernel))
  exact h.mono srI (by decide +kernel)

def clI := (aI.mul ((slI.mul (EI true)).add (srI.mul (EI false))))
theorem clF : Fit clI cl :=
  (aF.mul ((slF.mul (EF true)).add (srF.mul (EF false))))

def crI := ((aI).neg.mul (slI.add srI))
theorem crF : Fit crI cr :=
  ((aF).neg.mul (slF.add srF))

def y4I := (divI (n6I).neg aI)
theorem y4F : Fit y4I y4 :=
  ((n6F).neg.div aF (by decide +kernel))

def y3I := (divI (subI ((((numI 2).mul bI).mul y4I).add crI) n5I) aI)
theorem y3F : Fit y3I y3 :=
  (((((twoF.mul bF).mul y4F).add crF).sub n5F).div aF (by decide +kernel))

def y2I := (divI (subI (((((numI 2).mul bI).mul y3I).add (k0I.mul y4I)).add clI) n4I) aI)
theorem y2F : Fit y2I y2 :=
  ((((((twoF.mul bF).mul y3F).add (k0F.mul y4F)).add clF).sub n4F).div aF (by decide +kernel))

def y1I := (divI (subI (subI ((((numI 2).mul bI).mul y2I).add (k0I.mul y3I)) (((numI 2).mul Z0I).mul crI)) n3I) aI)
theorem y1F : Fit y1I y1 :=
  ((((((twoF.mul bF).mul y2F).add (k0F.mul y3F)).sub ((twoF.mul Z0F).mul crF)).sub n3F).div aF (by decide +kernel))

def y0I := (divI (subI (subI ((((numI 2).mul bI).mul y1I).add (k0I.mul y2I)) (((numI 2).mul Z0I).mul clI)) n2I) aI)
theorem y0F : Fit y0I y0 :=
  ((((((twoF.mul bF).mul y1F).add (k0F.mul y2F)).sub ((twoF.mul Z0F).mul clF)).sub n2F).div aF (by decide +kernel))

def d0I := (subI (divI y0I Z0I) (Z0I.mul y4I))
theorem d0F : Fit d0I d0 :=
  ((y0F.div Z0F (by decide +kernel)).sub (Z0F.mul y4F))

def d2I := (y2I.add (((numI 2).mul Z0I).mul y4I))
theorem d2F : Fit d2I d2 :=
  (y2F.add ((twoF.mul Z0F).mul y4F))

def l0I := intI (-94128) (-94108) (10^5)
theorem l0F : Fit l0I l0 := by
  have h := ((d0F.add d2F).div twoF (by decide +kernel))
  exact h.mono l0I (by decide +kernel)

def l1I := intI (108177452) (108177472) (10^5)
theorem l1F : Fit l1I l1 := by
  have h := (((y1F.add (Z0F.mul y3F)).div twoF (by decide +kernel)).add (mF.mul gF))
  exact h.mono l1I (by decide +kernel)

def l2I := intI (3292019) (3292039) (10^5)
theorem l2F : Fit l2I l2 := by
  have h := (y3F.div twoF (by decide +kernel))
  exact h.mono l2I (by decide +kernel)

def l3I := intI (-3330026) (-3330006) (10^5)
theorem l3F : Fit l3I l3 := by
  have h := ((d0F.sub d2F).div ((twoF.mul twoF).mul rootF) (by decide +kernel))
  exact h.mono l3I (by decide +kernel)

end Low77.Fractions.Bound

/-! # Uniform affine approximation of the cut integral on the low test range -/
namespace Low77
open Quartic77.Fixed Bounds
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F t : ℝ} {j : Bool}

namespace Fractions.Bound

theorem log_fit {a : _root_.Dyadic.Box} (h : Fit a t) (l r n u v m : ℤ)
    (hi : 0 < n ∧ l*_root_.Dyadic.S ≤ a.lo*n ∧ a.hi*n ≤ r*_root_.Dyadic.S)
    (ho : LogOK l r n u v m) : Fit (intI u v m) (Real.log t) :=
  intF u v m ho.2.2.1 (ho.bounds (h.range l r n hi))

def qlogI (j : Bool) := if j then intI (-300983940) (-300983930) (10^8)
  else intI (-10042433) (-10042423) (10^8)

theorem qlogF (ht : |t-epX j| ≤ 1/10^12) : Fit (qlogI j) (Real.log (Q t)) := by
  have h := QF (stripF ht)
  cases j
  · exact log_fit h (9044535980) (9044535988) (10^10) (-10042433) (-10042423) (10^8) (by decide +kernel) (by decide +kernel)
  · exact log_fit h (492995976) (492995984) (10^10) (-300983940) (-300983930) (10^8) (by decide +kernel) (by decide +kernel)

def plusLogI (j : Bool) := if j then intI (63760228) (63760238) (10^8)
  else intI (-17959197) (-17959187) (10^8)

theorem plusLogF (ht : |t-epX j| ≤ 1/10^12) : Fit (plusLogI j) (Real.log (root+t)) := by
  have h := rootF.add (stripF ht)
  cases j
  · exact log_fit h (8356111395) (8356111403) (10^10) (-17959197) (-17959187) (10^8) (by decide +kernel) (by decide +kernel)
  · exact log_fit h (18919391917) (18919391925) (10^10) (63760228) (63760238) (10^8) (by decide +kernel) (by decide +kernel)

def minusLogI (j : Bool) := if j then intI (-364744173) (-364744163) (10^8)
  else intI (7916759) (7916769) (10^8)

theorem minusLogF (ht : |t-epX j| ≤ 1/10^12) : Fit (minusLogI j) (Real.log (root-t)) := by
  have h := rootF.sub (stripF ht)
  cases j
  · exact log_fit h (10823857592) (10823857600) (10^10) (7916759) (7916769) (10^8) (by decide +kernel) (by decide +kernel)
  · exact log_fit h (260577071) (260577079) (10^10) (-364744173) (-364744163) (10^8) (by decide +kernel) (by decide +kernel)

def crossLogI := intI (88986425) (88986435) (10^8)

def crossing (y : Bool → ℝ) := Quartic77.Fixed.Dyadic.Contact.a*(y true-epX false)*(epX true-y false)

theorem crossLogF {y : Bool → ℝ} (hf : ∀ j, |y j-epX j| ≤ 1/10^12) :
    Fit crossLogI (Real.log (crossing y)) := by
  have h := (aF.mul ((stripF (hf true)).sub (EF false))).mul ((EF true).sub (stripF (hf false)))
  exact log_fit h (24347992248) (24347992256) (10^10) (88986425) (88986435) (10^8) (by decide +kernel) (by decide +kernel)

def regularI (j : Bool) :=
  let t := stripI j
  (((y4I.mul t).add (divI ((l0I.mul t).add l1I) (QI t))).add (l2I.mul (qlogI j))).add
    (l3I.mul (subI (plusLogI j) (minusLogI j)))

theorem regularF (ht : |t-epX j| ≤ 1/10^12) : Fit (regularI j) (regular t) := by
  have h := stripF ht
  have hp := ((l0F.mul h).add l1F).div (QF h) (by cases j <;> decide +kernel)
  exact (((y4F.mul h).add hp).add (l2F.mul (qlogF ht))).add (l3F.mul ((plusLogF ht).sub (minusLogF ht)))

def intercept (y : Bool → ℝ) :=
  regular (y true)-regular (y false)-(sr-sl)*Real.log (crossing y)-
    Chart.m*(sr*Real.log (Q (y true))-sl*Real.log (Q (y false)))

theorem intercept_bounds {y : Bool → ℝ} (hf : ∀ j, |y j-epX j| ≤ 1/10^12) :
    -5341216/10 ≤ intercept y ∧ intercept y ≤ -5341214/10 := by
  have h₁ := (regularF (hf true)).sub (regularF (hf false))
  have h₂ := (srF.sub slF).mul (crossLogF hf)
  have h₃ := mF.mul ((srF.mul (qlogF (hf true))).sub (slF.mul (qlogF (hf false))))
  have h := ((h₁.sub h₂).sub h₃).range (-5341216) (-5341214) 10 (by decide +kernel)
  push_cast at h
  exact h

theorem alpha_bounds : -185763710/1000 ≤ alpha ∧ alpha ≤ -185763700/1000 := by
  have h := (mF.mul (srF.sub slF)).range (-185763710) (-185763700) 1000 (by decide +kernel)
  push_cast at h
  exact h

theorem affine_error {y : Bool → ℝ} (hl : -31 < F) (hu : F ≤ 0)
    (he : ∀ j, |y j-epX j| ≤ 1/10^12) :
    |alpha*F + intercept y - (-534122-185764*F)| ≤ 20 := by
  obtain ⟨ha,hb⟩ := alpha_bounds
  obtain ⟨hc,hd⟩ := intercept_bounds he
  rw [abs_le]
  constructor <;> linarith only [hc,hd,hl,hu,mul_le_mul_of_nonpos_right ha hu,mul_le_mul_of_nonpos_right hb hu]

end Fractions.Bound

theorem cut_approx (hf : Good F) (hl : -31 < F) (hu : F ≤ 0)
    (he : ∀ j, |x j F-epX j| ≤ 1/10^12) :
    |diff cut F - (-534122-185764*F)| ≤ 20 := by
  rw [Fractions.cut_eq hf]
  exact Fractions.Bound.affine_error (y:=fun j => x j F) hl hu he

end
end Low77
