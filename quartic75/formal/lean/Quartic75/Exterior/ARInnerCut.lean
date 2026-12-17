import Quartic75.Exterior.ARShiftBase
import Quartic75.Low.LOWall

/-! # The inner cut after eliminating the two large logarithms -/
namespace RingChord.InnerCut
open Quartic75 LowChord.Bounds LowChord.Fractions.Bound
open LowChord (epX LogOK)
open LowChord.Fractions (sr sl root alpha regular)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F t : ℝ} {j : Bool}

def cross (F : ℝ) := Dyadic.Contact.a*(x true true F-epX false)*(epX true-x true false F)
def offset (F : ℝ) := diff true regular F - (sr-sl)*Real.log (cross F) -
  Chart.m*(sr*Real.log (Q (x true true F))-sl*Real.log (Q (x true false F)))

private theorem gaps (hf : F ∈ band) (j : Bool) :
    x true j F-epX false ≠ 0 ∧ epX true-x true j F ≠ 0 := by
  have h := (hit true j hf).neg.ne
  rw [LowChord.K_split] at h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h),right_ne_zero_of_mul h⟩

private theorem logs (hf : F ∈ band) (j : Bool) :
    Chart.m*(F-Real.log (Q (x true j F))) = Real.log Dyadic.Contact.a +
      Real.log (x true j F-epX false) + Real.log (epX true-x true j F) := by
  obtain ⟨hl,hr⟩ := gaps hf j
  have he : Real.log (Q (x true j F))+Real.log (K (x true j F))/Chart.m = F :=
    (hit true j hf).level
  rw [LowChord.K_split,Real.log_mul (mul_ne_zero Dyadic.Contact.a_pos.ne' hl) hr,
    Real.log_mul Dyadic.Contact.a_pos.ne' hl] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

theorem cut_eq (hf : F ∈ band) : diff true cut F = alpha*F + offset F := by
  have hl := (gaps hf true).1
  have hr := (gaps hf false).2
  unfold alpha offset diff cut LowChord.Fractions.primitive cross
  rw [Real.log_mul (mul_ne_zero Dyadic.Contact.a_pos.ne' hl) hr,
    Real.log_mul Dyadic.Contact.a_pos.ne' hl]
  linear_combination sl*(logs hf false)-sr*(logs hf true)

theorem log_fit {a : Dyadic.Box} (h : Fit a t) (l r n u v m : ℤ)
    (hi : 0 < n ∧ l*Dyadic.S ≤ a.lo*n ∧ a.hi*n ≤ r*Dyadic.S)
    (ho : LogOK l r n u v m) : Fit (intI u v m) (Real.log t) :=
  intF u v m ho.2.2.1 (ho.bounds (h.range l r n hi))

theorem qlogF (ht : t ∈ strip j) : Fit (qlogI j) (Real.log (Q t)) := by
  have h := QF (RingChord.stripF ht)
  cases j
  · exact log_fit h 92000412 92000501 100000000 (-8337716) (-8337614) 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 11595835 11596492 100000000 (-215452423) (-215446752) 100000000
      (by decide +kernel) (by decide +kernel)

theorem plusLogF (ht : t ∈ strip j) : Fit (plusLogI j) (Real.log (root+t)) := by
  have h := rootF.add (RingChord.stripF ht)
  cases j
  · exact log_fit h 84950775 84951140 100000000 (-16309824) (-16309389) 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 187049585 187049950 100000000 62620353 62620553 100000000
      (by decide +kernel) (by decide +kernel)

theorem minusLogF (ht : t ∈ strip j) : Fit (minusLogI j) (Real.log (root-t)) := by
  have h := rootF.sub (RingChord.stripF ht)
  cases j
  · exact log_fit h 108298135 108298500 100000000 7971772 7972114 100000000
      (by decide +kernel) (by decide +kernel)
  · exact log_fit h 6199325 6199690 100000000 (-278072980) (-278067087) 100000000
      (by decide +kernel) (by decide +kernel)

theorem crossLogF (hf : F ∈ band) : Fit crossLogI (Real.log (cross F)) := by
  have h := (aF.mul ((RingChord.stripF (mem_strip hf true)).sub (EF false))).mul ((EF true).sub (RingChord.stripF (mem_strip hf false)))
  exact log_fit h 266534910 266536795 100000000 98033502 98034214 100000000 (by decide +kernel) (by decide +kernel)

theorem regularF (ht : t ∈ strip j) : Fit (regularI j) (regular t) := by
  have h := RingChord.stripF ht
  have hp := ((l0F.mul h).add l1F).div (QF h) (by cases j <;> decide +kernel)
  exact (((y4F.mul h).add hp).add (l2F.mul (qlogF ht))).add (l3F.mul ((plusLogF ht).sub (minusLogF ht)))

theorem offset_bounds (hf : F ∈ band) :
    -272466/10 ≤ offset F ∧ offset F ≤ -272442/10 := by
  have h₁ := (regularF (mem_strip hf true)).sub (regularF (mem_strip hf false))
  have h₂ := (srF.sub slF).mul (crossLogF hf)
  have h₃ := mF.mul ((srF.mul (qlogF (mem_strip hf true))).sub (slF.mul (qlogF (mem_strip hf false))))
  have h := ((h₁.sub h₂).sub h₃).range (-272466) (-272442) 10 (by decide +kernel)
  push_cast at h
  exact h

theorem cut_bounds (hf : F ∈ band) :
    -272454/10-13977347/1000*F-14/10 ≤ diff true cut F ∧
    diff true cut F ≤ -272454/10-13977347/1000*F+14/10 := by
  obtain ⟨ha,hb⟩ := alpha_bounds
  obtain ⟨hc,hd⟩ := offset_bounds hf
  have hp : F ≤ 0 := by linarith only [hf.2]
  rw [cut_eq hf]
  constructor <;> linarith only [hc,hd,hf.1,mul_le_mul_of_nonpos_right ha hp,mul_le_mul_of_nonpos_right hb hp]

#print axioms cut_bounds
end
end RingChord.InnerCut
