import Quartic75.Low.LOWallIntegral
import Quartic75.Low.LOWallBox
import Quartic75.Low.LOLog

/-! # Uniform affine approximation of the cut integral on the low test range -/
namespace LowChord
open Quartic75 Bounds
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F t : ℝ} {j : Bool}

namespace Fractions.Bound

private theorem log_fit {a : Dyadic.Box} (h : Fit a t) (l r n u v m : ℤ)
    (hi : 0 < n ∧ l*Dyadic.S ≤ a.lo*n ∧ a.hi*n ≤ r*Dyadic.S)
    (ho : LogOK l r n u v m) : Fit (intI u v m) (Real.log t) :=
  intF u v m ho.2.2.1 (ho.bounds (h.range l r n hi))

def qlogI (j : Bool) := if j then intI (-215452423) (-215446752) 100000000
  else intI (-8337716) (-8337614) 100000000

theorem qlogF (ht : t ∈ strip j) : Fit (qlogI j) (Real.log (Q t)) := by
  have h := QF (stripF ht)
  cases j
  · exact log_fit h 92000412 92000501 100000000 (-8337716) (-8337614) 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 11595835 11596492 100000000 (-215452423) (-215446752) 100000000
      (by decide +kernel) (by decide +kernel)

def plusLogI (j : Bool) := if j then intI 62620353 62620553 100000000
  else intI (-16309824) (-16309389) 100000000

theorem plusLogF (ht : t ∈ strip j) : Fit (plusLogI j) (Real.log (root+t)) := by
  have h := rootF.add (stripF ht)
  cases j
  · exact log_fit h 84950775 84951140 100000000 (-16309824) (-16309389) 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 187049585 187049950 100000000 62620353 62620553 100000000
      (by decide +kernel) (by decide +kernel)

def minusLogI (j : Bool) := if j then intI (-278072980) (-278067087) 100000000
  else intI 7971772 7972114 100000000

theorem minusLogF (ht : t ∈ strip j) : Fit (minusLogI j) (Real.log (root-t)) := by
  have h := rootF.sub (stripF ht)
  cases j
  · exact log_fit h 108298135 108298500 100000000 7971772 7972114 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 6199325 6199690 100000000 (-278072980) (-278067087) 100000000
      (by decide +kernel) (by decide +kernel)

def crossLogI := intI 98033502 98034214 100000000
theorem crossLogF (hf : Window F) : Fit crossLogI (Real.log (cross F)) := by
  have h := (aF.mul ((stripF (hf.mem true)).sub (EF false))).mul ((EF true).sub (stripF (hf.mem false)))
  exact log_fit h 266534910 266536795 100000000 98033502 98034214 100000000 (by decide +kernel) (by decide +kernel)

def regularI (j : Bool) :=
  let t := stripI j
  (((y4I.mul t).add (divI ((l0I.mul t).add l1I) (QI t))).add (l2I.mul (qlogI j))).add
    (l3I.mul (subI (plusLogI j) (minusLogI j)))

theorem regularF (ht : t ∈ strip j) : Fit (regularI j) (regular t) := by
  have h := stripF ht
  have hp := ((l0F.mul h).add l1F).div (QF h) (by cases j <;> decide +kernel)
  exact (((y4F.mul h).add hp).add (l2F.mul (qlogF ht))).add (l3F.mul ((plusLogF ht).sub (minusLogF ht)))

theorem offset_bounds (hf : Window F) :
    -272466/10 ≤ offset F ∧ offset F ≤ -272442/10 := by
  have h₁ := (regularF (hf.mem true)).sub (regularF (hf.mem false))
  have h₂ := (srF.sub slF).mul (crossLogF hf)
  have h₃ := mF.mul ((srF.mul (qlogF (hf.mem true))).sub (slF.mul (qlogF (hf.mem false))))
  have h := ((h₁.sub h₂).sub h₃).range (-272466) (-272442) 10 (by decide +kernel)
  push_cast at h
  exact h

theorem alpha_bounds : -13977348/1000 ≤ alpha ∧ alpha ≤ -13977346/1000 := by
  have h := (mF.mul (srF.sub slF)).range (-13977348) (-13977346) 1000 (by decide +kernel)
  push_cast at h
  exact h

end Fractions.Bound

theorem cut_bounds (hf : Window F) :
    -272454/10-13977347/1000*F-14/10 ≤ diff cut F ∧
    diff cut F ≤ -272454/10-13977347/1000*F+14/10 := by
  obtain ⟨ha,hb⟩ := Fractions.Bound.alpha_bounds
  obtain ⟨hc,hd⟩ := Fractions.Bound.offset_bounds hf
  obtain ⟨hl,hu⟩ := hf.f_range
  have hp : F ≤ 0 := by linarith only [hu]
  rw [Fractions.cut_eq hf.good]
  constructor <;> linarith only [hc,hd,hl,mul_le_mul_of_nonpos_right ha hp,mul_le_mul_of_nonpos_right hb hp]

#print axioms cut_bounds
end
end LowChord
