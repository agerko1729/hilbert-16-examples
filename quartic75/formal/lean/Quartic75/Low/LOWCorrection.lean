import Quartic75.Low.LOWMarks
import Quartic75.Low.LOWGap

/-! # Upper and lower estimates on the positive change-of-variable correction -/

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

lemma Hdiv {z : ℝ} (hz : 0 < z) :
    H false z / z = (m-1)*a₀/z + m*b₀ + (m+1)*c₀*z := by
  rw [Hor]; field_simp

lemma corr_box {y x : ℝ} (hs : s ∈ Icc (0:ℝ) (284/1000))
    (ht : Real.exp F ≤ 11413/10^5) (hx : 0 < x) (hy : 0 < y)
    (hz : x ≤ Z₀ F s) (hw : y ≤ w F s) :
    corr F s ≤ (735*(49/100)/x + 736*(461/100) + 737*(101/100)) / (735*(115/10)*y^2) := by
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
  have hm₁ : m-1 ≤ 735 := by linarith only [mBounds.2]
  have hm₂ : m+1 ≤ 737 := by linarith only [mBounds.2]
  have hδ : 115/10 ≤ δ := by linarith only [dBounds.1]
  have hm' := mBounds.1
  have hm'' := mBounds.2
  have h₀ := aBounds.2
  have h₁ := bBounds.2
  have h₂ := cBounds.2
  calc
    _ ≤ _ := corr_bound hs.1
    _ = (H false (Z₀ F s) / Z₀ F s) / (m*δ*(w F s)^2) := by ring
    _ ≤ (735*(49/100)/x+736*(461/100)+737*(101/100)*1)/(735*(115/10)*y^2) := by
      rw [Hdiv hv]
      gcongr
    _ = _ := by rw [mul_one]

lemma corr_mid (ht : Real.exp F = 44/1000) (hs : s ∈ Icc (0:ℝ) (284/1000)) :
    corr F s ≤ 900 := by
  have hl := zl (F:=F) (by linarith only [ht]) s
  rw [ht] at hl
  exact (corr_box hs (by linarith only [ht]) (by norm_num) (by norm_num) hl (w44 ht s)).trans (by norm_num)

lemma corr_high (ht : Real.exp F = 11/100) (hs : s ∈ Icc (0:ℝ) (284/1000)) :
    corr F s ≤ 120 := by
  have hl := zl (F:=F) (by linarith only [ht]) s
  rw [ht] at hl
  exact (corr_box hs (by linarith only [ht]) (by norm_num) (by norm_num) hl (w11 ht s)).trans (by norm_num)

lemma A_last (ht : Real.exp F = 11413/10^5) (hs : s ∈ Icc (0:ℝ) (88/1000)) :
    90 ≤ A false F s := by
  have hp := pp
  have hz := Z_pos false F s
  have hδ := dp
  have hk := k_pos false F s
  have ha := ap
  have hb := bpos
  have hc := cp
  have hm := Chart.m_pos
  have hm₀ : 734 ≤ m-1 := by linarith only [mBounds.1]
  have hm₁ := mBounds.1
  have h₀ := aBounds.1
  have h₁ := bBounds.1
  have hzu : Z₀ F s ≤ 117/1000 := zup
    (by linarith only [bMono hs.1 hs.2,(bBoundsAt (88/1000)).2]) (by linarith only [ht])
  have hku : k₀ F s ≤ 95/1000 := by
    rw [keq]
    have hu : Z₀ F s-B₀ s ≤ 92/1000 := by
      linarith only [hzu,(bBoundsAt 0).1,bMono (s:=0) le_rfl hs.1]
    exact (mul_le_mul pBounds.2 hu (sub_nonneg.mpr (B_lt F s).le) (by norm_num)).trans (by norm_num)
  have hl : 6400 ≤ H false (Z₀ F s)/Z₀ F s := by
    rw [Hdiv hz]
    calc
      _ ≤ 734*(488/1000)/(117/1000) + 735*(46/10) := by norm_num
      _ ≤ (m-1)*a₀/Z₀ F s + m*b₀ := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hu : p*Z₀ F s + m*k₀ F s ≤ 71 := by
    linarith only [mul_le_mul pBounds.2 hzu hz.le (by norm_num),
      mul_le_mul mBounds.2 hku hk.le (by norm_num)]
  rw [A,←div_div,le_div_iff₀ (den_pos ..)]
  linarith only [hl,hu]

lemma corr_last (ht : Real.exp F = 11413/10^5) (hs : s ∈ Icc (0:ℝ) (88/1000)) :
    90*(1-s/(88/1000)) ≤ corr F s := by
  have he := w11413_lo ht s
  have hh : 0 ≤ 1-s/(88/1000) := by linarith only [hs.2]
  exact mul_le_mul (A_last ht hs) (sub_le_sub_left (div_le_div_of_nonneg_left hs.1 (by norm_num) he) _) hh
    (Apos F s).le

lemma lower_last {r : ℝ} (ht : Real.exp F = 11413/10^5) (hr : 88/1000 ≤ r) :
    39/10 ≤ ∫ s in 0..r, corr F s := by
  have hc := corr_cont F
  let a : ℝ → ℝ := fun s => 90*(1-s/(88/1000))
  let b : ℝ → ℝ := fun s => 90*(s-s^2/(176/1000))
  have ha : Continuous a := by unfold a; fun_prop
  have hb (s : ℝ) : HasDerivAt b (a s) s := by
    have hz := hasDerivAt_id' s
    apply ((hz.sub ((hz.pow 2).div_const (176/1000))).const_mul 90).congr_deriv
    simp only [a,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    ring
  have hi : (∫ s in 0..(88/1000:ℝ), a s) = b (88/1000) - b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hb s) (ha.intervalIntegrable _ _)
  calc
    _ ≤ ∫ s in 0..(88/1000:ℝ), a s := by rw [hi]; norm_num [b]
    _ ≤ ∫ s in 0..(88/1000:ℝ), corr F s :=
      intervalIntegral.integral_mono_on (by norm_num) (ha.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun _ hs => corr_last ht hs)
    _ ≤ _ := enlarge hc (corr_pos F) le_rfl (by norm_num) hr

end
end LowChord.West
