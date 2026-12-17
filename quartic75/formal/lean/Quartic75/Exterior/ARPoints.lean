import Quartic75.Exterior.ARRange
import Quartic75.Low.LOEndBand

/-! # Axis coordinates at the four wall contacts -/
namespace RingChord
open Quartic75 Set LowChord.Bounds
open LowChord (epX)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {F s : ℝ}

theorem innerFit (hs : |s-epX j| ≤ 1/10^30) : Fit (stripI j) s := by
  have h : Fit (intI (-1) 1 (10^30)) (s-epX j) :=
    intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2])
  have h' := h.add (EF j)
  rw [sub_add_cancel] at h'
  exact h'.mono _ (by cases j <;> decide +kernel)

theorem window_u (hf : F ∈ band) :
    -14717/10^6 ≤ X true (x true false F) ∧ X true (x true false F) ≤ -14710/10^6 ∧
      935914/10^6 ≤ X true (x true true F) ∧ X true (x true true F) ≤ 935918/10^6 := by
  have h := (XF true (innerFit (hit true false hf).inner_dist)).range (-14717) (-14710) (10^6)
    (by decide +kernel)
  have k := (XF true (innerFit (hit true true hf).inner_dist)).range 935914 935918 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

theorem window_w (hf : F ∈ band) :
    -282453/10^6 ≤ X false (x true false F) ∧ X false (x true false F) ≤ -282450/10^6 ∧
      89995/10^6 ≤ X false (x true true F) ∧ X false (x true true F) ≤ 89997/10^6 := by
  have h := (XF false (innerFit (hit true false hf).inner_dist)).range (-282453) (-282450) (10^6)
    (by decide +kernel)
  have k := (XF false (innerFit (hit true true hf).inner_dist)).range 89995 89997 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

def outerI (j : Bool) := if j then intI 9625 9665 10000 else intI (-9665) (-9625) 10000

theorem Hit.outerFit (h : Hit false j F s) : Fit (outerI j) s := by
  have h₁ : Q s < 6/1000 := h.edge.1
  have h₂ := h.pos
  rw [LowChord.Q_eq,← sq_abs s] at h₁ h₂
  have hl : 9625/10000 ≤ |s| ∧ |s| ≤ 9665/10000 := by
    constructor <;> nlinarith only [h₁,h₂,Peak75.d_bounds.1,Peak75.d_bounds.2,abs_nonneg s]
  cases j
  · rw [abs_of_neg (show s < 0 from h.side)] at hl
    exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hl.1,hl.2])
  · rw [abs_of_pos (show 0 < s from h.side)] at hl
    exact intF _ _ _ (by norm_num) (by push_cast; exact hl)

theorem outer_u (hf : F ∈ band) (_hs : Real.exp F ≤ 3/1000) :
    -81/100 ≤ X true (x false false F) ∧ X true (x false false F) ≤ -80/100 ∧
      99/100 ≤ X true (x false true F) ∧ X true (x false true F) ≤ 994/1000 := by
  have h := (XF true (hit false false hf).outerFit).range (-81) (-80) 100 (by decide +kernel)
  have k := (XF true (hit false true hf).outerFit).range 990 994 1000 (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

theorem outer_w (hf : F ∈ band) (_hs : Real.exp F ≤ 3/1000) :
    -60/100 ≤ X false (x false false F) ∧ X false (x false false F) ≤ -59/100 ∧
      111/1000 ≤ X false (x false true F) ∧ X false (x false true F) ≤ 113/1000 := by
  have h := (XF false (hit false false hf).outerFit).range (-60) (-59) 100 (by decide +kernel)
  have k := (XF false (hit false true hf).outerFit).range 111 113 1000 (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

#print axioms outer_u
#print axioms window_w
end
end RingChord
