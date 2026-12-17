import Quartic75.Low.LOWMap

/-! # Explicit amplitude bounds at the four moderate probes -/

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

lemma w36 (h : Real.exp F = 36/1000) : w F 0 ≤ 32/1000 := by
  apply w_le (by norm_num)
  apply zup
  · linarith only [(bBoundsAt (32/1000)).1,(bBoundsAt 0).2]
  · linarith only [h,(bBoundsAt (32/1000)).1]

lemma w44 (h : Real.exp F = 44/1000) (s : ℝ) : 41/1000 ≤ w F s := by
  apply le_w (by norm_num)
  linarith only [(bBoundsAt (41/1000)).2,h,zl (F:=F) (by linarith only [h]) s]

lemma w11 (h : Real.exp F = 11/100) (s : ℝ) : 87/1000 ≤ w F s := by
  apply le_w (by norm_num)
  by_contra! hz
  have hk : k₀ F s ≤ 1/5 := by
    rw [keq]
    have hh : Z₀ F s-B₀ s ≤ 12/100 := by linarith only [hz,(bBoundsAt (87/1000)).2,bp s]
    have ht := mul_le_mul pBounds.2 hh (sub_nonneg.mpr (B_lt F s).le) (by norm_num)
    linarith only [ht]
  have hl : 9999/10^4 ≤ Real.exp F/Z₀ F s := by
    rw [le_div_iff₀ (Z_pos ..)]
    linarith only [hz,(bBoundsAt (87/1000)).2,h]
  have hu := Real.rpow_le_rpow (show (0:ℝ) ≤ 9999/10^4 by norm_num) hl Chart.m_pos.le
  rw [←kpow] at hu
  have ha := one_add_mul_self_le_rpow_one_add
    (show (-1:ℝ) ≤ -(1/10^4) by norm_num) (show 1 ≤ m by linarith only [mBounds.1])
  rw [show 1+ -(1/10^4:ℝ)=9999/10^4 by norm_num] at ha
  linarith only [ha,hu,hk,mBounds.2]

lemma w11413 (h : Real.exp F = 11413/10^5) : w F 0 ≤ 89275/10^6 := by
  apply w_le (by norm_num)
  by_contra! hz
  have hb := (bBoundsAt (89275/10^6)).1
  have hk := k91 (F:=F) (s:=0) (by linarith only [h,hz,hb])
  have hh : 89/1000 ≤ Z₀ F 0-B₀ 0 := by linarith only [hz,hb,(bBoundsAt 0).2]
  have ht := mul_le_mul pBounds.1 hh (by norm_num) pp.le
  rw [keq] at hk
  linarith only [ht,hk]

lemma w11413_lo (h : Real.exp F = 11413/10^5) (s : ℝ) : 88/1000 ≤ w F s := by
  apply le_w (by norm_num)
  linarith only [(bBoundsAt (88/1000)).2,h,zl (F:=F) (by linarith only [h]) s]

lemma mark_R (h : Real.exp F ≤ 11413/10^5) (hl : 0 ≤ s) (hr : s ≤ 89997/10^6) :
    w F s ≤ 9002/10^5 := by
  apply w_le (by norm_num)
  have hb := (bBoundsAt (9002/10^5)).1
  exact zup (by linarith only [bMono hl hr,(bBoundsAt (89997/10^6)).2,hb]) (by linarith only [h,hb])

lemma mark_L (h : Real.exp F ≤ 11413/10^5) (hl : 0 ≤ s) (hr : s ≤ 282453/10^6) :
    w F s ≤ 284/1000 := by
  apply w_le (by norm_num)
  have hb := (bBoundsAt (284/1000)).1
  exact zup (by linarith only [bMono hl hr,(bBoundsAt (282453/10^6)).2,hb]) (by linarith only [h,hb])

end
end LowChord.West
