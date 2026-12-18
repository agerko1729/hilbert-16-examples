import Quartic77.Macro.LOWMap
import Quartic77.Macro.LOWGap

/-! # Upper and lower estimates on the positive change-of-variable correction -/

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

lemma Hdiv {z : ℝ} (hz : 0 < z) :
    H false z / z = (m-1)*a₀/z + m*b₀ + (m+1)*c₀*z := by
  rw [Hor]; field_simp

lemma corr_box {y x : ℝ} (hs : s ∈ Icc (0:ℝ) (31/100))
    (ht : Real.exp F ≤ 485/10000) (hx : 0 < x) (hy : 0 < y)
    (hz : x ≤ Z₀ F s) (hw : y ≤ w F s) :
    corr F s ≤ (2789*(47/100)/x + 2789*(44/10) + 2790*(101/100)) / (2789*(94/10)*y^2) := by
  have hm := Chart.m_pos
  have ha := ap
  have hb := bpos
  have hc := cp
  have hp := pp
  have hd := dp
  have hr := wp F s
  have hv := Z_pos false F s
  have hu := B_upper hs.1 hs.2
  have hzu : Z₀ F s ≤ 1 := zup (by linarith only [hu]) (by linarith only [ht])
  have hm₀ : 0 < m-1 := by linarith only [mBounds.1]
  have hm₁ : m-1 ≤ 2789 := by linarith only [mBounds.2]
  have hm₂ : m+1 ≤ 2790 := by linarith only [mBounds.2]
  have hδ : 94/10 ≤ δ := by linarith only [dBounds.1]
  have hm' := mBounds.1
  have hm'' := mBounds.2
  have h₀ := aBounds.2
  have h₁ := bBounds.2
  have h₂ := cBounds.2
  calc
    _ ≤ _ := corr_bound hs.1
    _ = (H false (Z₀ F s) / Z₀ F s) / (m*δ*(w F s)^2) := by ring
    _ ≤ (2789*(47/100)/x+2789*(44/10)+2790*(101/100)*1)/(2789*(94/10)*y^2) := by
      rw [Hdiv hv]
      gcongr
    _ = _ := by rw [mul_one]

lemma mark_mid (ht : Real.exp F = 18/1000) (s : ℝ) : 229/10000 ≤ w F s :=
  le_w (by norm_num) (le_trans (by linarith only [(bBoundsAt (229/10000)).2,ht])
    (zl (F:=F) (by linarith only [ht]) s))

lemma corr_mid (ht : Real.exp F = 18/1000) (hs : s ∈ Icc (0:ℝ) (31/100)) :
    corr F s ≤ 6500 := by
  have hl := zl (F:=F) (by linarith only [ht]) s
  rw [ht] at hl
  exact (corr_box hs (by linarith only [ht]) (by norm_num) (by norm_num)
    hl (mark_mid ht s)).trans (by norm_num)

lemma mark_high (ht : Real.exp F = 44/1000) (s : ℝ) : 574/10000 ≤ w F s :=
  le_w (by norm_num) (le_trans (by linarith only [(bBoundsAt (574/10000)).2,ht])
    (zl (F:=F) (by linarith only [ht]) s))

lemma corr_high (ht : Real.exp F = 44/1000) (hs : s ∈ Icc (0:ℝ) (31/100)) :
    corr F s ≤ 540 := by
  have hl := zl (F:=F) (by linarith only [ht]) s
  rw [ht] at hl
  exact (corr_box hs (by linarith only [ht]) (by norm_num) (by norm_num)
    hl (mark_high ht s)).trans (by norm_num)

end
end Low77.West
