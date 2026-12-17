import Quartic75.Low.LOWScale
import Quartic75.Low.LOAxisBase

/-! # Positive W coefficients and elementary estimates on the conic -/

namespace LowChord.West
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m
local notation "p" => C false
local notation "δ" => d false
local notation "a₀" => a false
local notation "b₀" => b false
local notation "B₀" => B false
local notation "Z₀" => Z false
local notation "k₀" => k false
variable {s F : ℝ}

def c₀ := c false + beta false
def ratio (F s : ℝ) := Z₀ F s / B₀ s
def gap (F s : ℝ) := D false F s - A false F s
def Ends (L R : ℝ) := -282453/10^6 ≤ L ∧ L ≤ -282450/10^6 ∧
  89995/10^6 ≤ R ∧ R ≤ 89997/10^6

lemma pp : 0 < p := C_pos _
lemma dp : 0 < δ := Dyadic.ChordForm.delta_pos
lemma bp (s : ℝ) : 0 < B₀ s := EllipseRef.zw_pos s

private lemma cast_range {x y z : ℚ} (h : x ≤ y ∧ y ≤ z) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ z := ⟨Rat.cast_le.mpr h.1,Rat.cast_le.mpr h.2⟩

lemma pBounds : 102575234/10^8 ≤ p ∧ p ≤ 102575235/10^8 := by
  have h := cast_range Data.p_bounds
  push_cast at h
  change _ ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma dBounds : 11506047/10^6 ≤ δ ∧ δ ≤ 11506048/10^6 := by
  have h := cast_range Data.q_bounds
  push_cast at h
  change _ ≤ (Data.q:ℝ)-p ∧ (Data.q:ℝ)-p ≤ _
  constructor <;> linarith only [h.1,h.2,pBounds.1,pBounds.2]

lemma aBounds : 488/1000 ≤ a₀ ∧ a₀ ≤ 49/100 := by
  have h := cast_range Data.a0_bounds
  push_cast at h
  change _ ≤ (Data.a0:ℝ) ∧ (Data.a0:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma bBounds : 46/10 ≤ b₀ ∧ b₀ ≤ 461/100 := by
  have h := cast_range Data.a1_bounds
  push_cast at h
  change _ ≤ (Data.a1:ℝ) ∧ (Data.a1:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma cBounds : 1 ≤ c₀ ∧ c₀ ≤ 101/100 := by
  unfold c₀ beta
  have he : c false = 1 := by norm_num [c,Data.a2]
  rw [he]
  have hm : 0 < 2*(m+1) := by linarith only [mBounds.1]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [←le_sub_iff_add_le',div_le_iff₀ hm]
    linarith only [mBounds.1]

lemma ap : 0 < a₀ := lt_of_lt_of_le (by norm_num) aBounds.1
lemma bpos : 0 < b₀ := lt_of_lt_of_le (by norm_num) bBounds.1
lemma cp : 0 < c₀ := lt_of_lt_of_le (by norm_num) cBounds.1

lemma bBoundsAt (s : ℝ) :
    251058/10^7+1121717/10^5*s^2 ≤ B₀ s ∧ B₀ s ≤ 251059/10^7+1121719/10^5*s^2 := by
  have hl : 1121717/10^5*p ≤ δ := by linarith only [pBounds.2,dBounds.1]
  have hu : δ ≤ 1121719/10^5*p := by linarith only [pBounds.1,dBounds.2]
  rw [B_eq, le_div_iff₀ pp,div_le_iff₀ pp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg s),pBounds.1]
  · linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s),pBounds.2]

lemma bMono {v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) : B₀ s ≤ B₀ v := by
  rw [B_eq,B_eq]
  have hp := pp
  have hd := dp
  gcongr

lemma B_lt (F s : ℝ) : B₀ s < Z₀ F s := by
  rw [Z_eq]
  exact lt_add_of_pos_right _ (div_pos (k_pos ..) pp)

lemma ratio_gt (F s : ℝ) : 1 < ratio F s := (one_lt_div (bp s)).mpr (B_lt F s)

lemma keq (F s : ℝ) : k₀ F s = p*(Z₀ F s-B₀ s) := by
  rw [Z_eq]
  field_simp [pp.ne']
  ring

lemma kpow (F s : ℝ) : k₀ F s = (Real.exp F/Z₀ F s)^m := by
  rw [Real.div_rpow (Real.exp_pos _).le (Z_pos ..).le,← Real.exp_mul,mul_comm F,
    eq_div_iff (Real.rpow_pos_of_pos (Z_pos ..) _).ne',mul_comm]
  exact weight_eq ..

lemma gap_cont (F : ℝ) : Continuous (gap F) := (Ds_cont false F).sub (As_cont false F)

lemma Hor (z : ℝ) : H false z = (m-1)*a₀+m*b₀*z+(m+1)*c₀*z^2 := by
  rw [H_eq,c₀,beta]
  have hn : m+1 ≠ 0 := by linarith only [mBounds.1]
  field_simp
  ring

lemma Hpos {z : ℝ} (hz : 0 < z) : 0 < H false z := by
  rw [Hor]
  have hm : 1 < m := by linarith only [mBounds.1]
  have hu := ap
  have hv := bpos
  have hw := cp
  positivity

lemma Apos (F s : ℝ) : 0 < A false F s :=
  div_pos (Hpos (Z_pos ..)) (mul_pos (Z_pos ..) (den_pos ..))

end
end LowChord.West
