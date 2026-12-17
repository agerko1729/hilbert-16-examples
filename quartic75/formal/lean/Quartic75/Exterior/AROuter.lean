import Quartic75.Exterior.ARRatio
import Quartic75.Low.LOMidData

/-! # Cancellation in the scaled outer periods and their slopes -/
namespace RingChord.Outer
open Quartic75
open LowChord (a b c beta H_eq powers₁ powers₂)
noncomputable section
set_option autoImplicit false
local notation "m" => Chart.m
variable {F s : ℝ} {i : Bool}

def quad (i : Bool) (z : ℝ) := (c i+beta i)*z^2
def poly (i : Bool) (z : ℝ) := a i+b i*z+quad i z
def factor (u i : Bool) (z r : ℝ) :=
  if u then (a i-quad i z-r*poly i z)/(1-r/m) else poly i z
def rho (i : Bool) (F s : ℝ) := C i*Z false i F s/k false i F s
def scaled (u i : Bool) (F s : ℝ) :=
  if u then m*Real.exp F*(A false i F s+outer i F s) else Real.exp F*outer i F s

private theorem cancellation (i : Bool) (z : ℝ) :
    m*poly i z-H i z=a i-quad i z := by
  rw [H_eq,poly]
  unfold quad beta
  field_simp [show m+1 ≠ 0 by linarith only [Chart.m_pos]]
  ring

theorem equation (u : Bool) (hr : Root false i F s (Z false i F s)) :
    scaled u i F s =
      (Real.exp F/Z false i F s)*factor u i (Z false i F s) (rho i F s)/k false i F s := by
  let z := Z false i F s
  let l := k false i F s
  have hz : 0 < z := hr.pos
  have hl : 0 < l := kAt_pos _ _
  have hm := Chart.m_pos
  have hn : C i*z-m*l < 0 := hr.sign
  have hw : z^m*l=weight F := power F hz
  have hv : outer i F s=poly i z/(z*l) := by
    change P i z/weight F=_
    rw [P,← hw,powers₁ hz,powers₂ hz,poly,quad]
    field_simp [hz.ne',hl.ne',(Real.rpow_pos_of_pos hz (m-2)).ne']
    ring
  cases u
  · change Real.exp F*outer i F s=(Real.exp F/z)*poly i z/l
    rw [hv]
    ring
  · change m*Real.exp F*(H i z/(z*(C i*z-m*l))+outer i F s) =
      (Real.exp F/z)*((a i-quad i z-C i*z/l*poly i z)/(1-C i*z/l/m))/l
    rw [hv,← cancellation]
    have ht : m*l-C i*z ≠ 0 := by linarith only [hn]
    have hh : 1-C i*z/l/m=(m*l-C i*z)/(m*l) := by field_simp
    rw [hh,show C i*z-m*l=-(m*l-C i*z) by ring]
    generalize ha : m*l-C i*z = v at ht ⊢
    field_simp [hz.ne',hl.ne',ht,hm.ne']
    rw [← ha]
    ring

theorem upper_k (hr : Root false i F s (Z false i F s)) (hs : |s| ≤ 1) :
    k false i F s ≤ 15 := by
  have hv := mul_nonneg (LowChord.C_pos i).le hr.pos.le
  have h := hr.eqn
  change _+k false i F s = _ at h
  have hu := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,one_pow] at hu
  have hdelta : 0 ≤ (Data.q:ℝ)-Data.p := by
    linarith only [LowChord.Mid.p_range.2,LowChord.Mid.q_range.1]
  cases i
  · change _ = (Data.p:ℝ)-1+((Data.q:ℝ)-Data.p)*s^2 at h
    linarith only [h,hv,LowChord.Mid.q_range.2,mul_le_mul_of_nonneg_left hu hdelta]
  · change _ = (Data.q:ℝ)-1+(-((Data.q:ℝ)-Data.p))*s^2 at h
    linarith only [h,hv,LowChord.Mid.q_range.2,mul_nonneg hdelta (sq_nonneg s)]

theorem tilt (hr : Root false i F s (Z false i F s))
    (hk : 18/1000 < k false i F s) (hs : |s| ≤ 1) :
    993/1000 ≤ Real.exp F/Z false i F s ∧ Real.exp F/Z false i F s ≤ 1007/1000 :=
  Ratio.ratio hr.pos hk.le (upper_k hr hs)

theorem z_bound (hr : Root false i F s (Z false i F s))
    (hk : 18/1000 < k false i F s) (hs : |s| ≤ 1) :
    Z false i F s ≤ 101/100*Real.exp F := by
  have h := (le_div_iff₀ hr.pos).mp (tilt hr hk hs).1
  linarith only [h,hr.pos]

theorem rho_pos (hr : Root false i F s (Z false i F s)) : 0 < rho i F s :=
  div_pos (mul_pos (LowChord.C_pos i) hr.pos) (kAt_pos _ _)
end
end RingChord.Outer
