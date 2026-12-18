import Quartic77.Macro.Axes
import Quartic77.Macro.LOWScale
import Quartic77.Macro.LOAxisBase

/-! # Positive W coefficients and elementary estimates on the conic -/

namespace Low77.West
open Quartic77.Fixed Set MeasureTheory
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
def Ends (L R : ℝ) := -308692/10^6 ≤ L ∧ L ≤ -308690/10^6 ∧
  62254/10^6 ≤ R ∧ R ≤ 62255/10^6

lemma pp : 0 < p := C_pos _
lemma dp : 0 < δ := Mid.d_pos
lemma bp (s : ℝ) : 0 < B₀ s := EllipseRef77.zw_pos s

lemma pBounds : 1013216/10^6 ≤ p ∧ p ≤ 1013217/10^6 := Mid.p_range

lemma dBounds : 9478313/10^6 ≤ δ ∧ δ ≤ 9478315/10^6 := by
  change _ ≤ (Data.q:ℝ)-p ∧ (Data.q:ℝ)-p ≤ _
  constructor <;> linarith only [Mid.q_range.1,Mid.q_range.2,pBounds.1,pBounds.2]

lemma aBounds : 46/100 ≤ a₀ ∧ a₀ ≤ 47/100 := by
  have h := Bounds.a0F.range 46 47 100 (by decide +kernel)
  push_cast at h
  exact h

lemma bBounds : 43/10 ≤ b₀ ∧ b₀ ≤ 44/10 := by
  have h := Bounds.a1F.range 43 44 10 (by decide +kernel)
  push_cast at h
  exact h

lemma cBounds : 1 ≤ c₀ ∧ c₀ ≤ 101/100 := by
  unfold c₀ beta
  have he : c false = 1 := by change ((1:ℚ):ℝ) = 1; norm_num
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
    13043/10^6+935466/10^5*s^2 ≤ B₀ s ∧ B₀ s ≤ 13045/10^6+935469/10^5*s^2 := by
  have hl : 935466/10^5*p ≤ δ := by linarith only [pBounds.2,dBounds.1]
  have hu : δ ≤ 935469/10^5*p := by linarith only [pBounds.1,dBounds.2]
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
end Low77.West
