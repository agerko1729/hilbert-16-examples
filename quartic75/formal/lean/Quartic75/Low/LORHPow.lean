import Quartic75.Low.LOData

/-! # Isolating the fractional part of the exponent near the lowest chord -/
namespace LowChord.RH
open Quartic75
noncomputable section
set_option autoImplicit false
local notation "a" => EllipseRef.A
local notation "m" => Chart.m

theorem a_bounds : 92020/10^5 ≤ a ∧ a ≤ 92021/10^5 := by
  have h1 := Rat.cast_le (K:=ℝ) |>.mpr Data.q_bounds.1
  have h2 := Rat.cast_le (K:=ℝ) |>.mpr Data.q_bounds.2
  push_cast at h1 h2
  have hg : (0:ℝ) < Data.q := by linarith only [h1]
  have hl : 1/(Data.q:ℝ) ≤ 7980/10^5 := by
    rw [div_le_iff₀ hg]; linarith only [h1]
  have hu : (7979:ℝ)/10^5 ≤ 1/(Data.q:ℝ) := by
    rw [le_div_iff₀ hg]; linarith only [h2]
  unfold EllipseRef.A
  constructor <;> linarith only [hl,hu]

theorem m_bounds : 5/91 ≤ m - 735 ∧ m - 735 ≤ 1/18 := by
  have h1 := Rat.cast_le (K:=ℝ) |>.mpr Data.m_bounds.1
  have h2 := Rat.cast_le (K:=ℝ) |>.mpr Data.m_bounds.2
  push_cast at h1 h2
  unfold Chart.m
  constructor <;> linarith only [h1,h2]

def extra (t : ℝ) := Real.exp ((m-735)*Real.log (a/t))

theorem extra_bounds {t : ℝ} (hl : 1544/10^25 ≤ t) (hu : t ≤ 2000/10^25) :
    15 ≤ extra t ∧ extra t ≤ 17 := by
  have hp : 0 < t := by linarith only [hl]
  have hg : 4*10^21 ≤ a/t := by
    rw [le_div_iff₀ hp]
    linarith only [hu,a_bounds.1]
  have hs : a/t ≤ 10^22 := by
    rw [div_le_iff₀ hp]
    linarith only [hl,a_bounds.2]
  have hf : 0 ≤ Real.log (a/t) := Real.log_nonneg (by linarith only [hg])
  have hz : 0 < a/t := div_pos EllipseRef.A_pos hp
  have h₁ : (15:ℝ)^91 ≤ (a/t)^5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hg 5)
  have h₂ : a/t ≤ (17:ℝ)^18 := hs.trans (by norm_num)
  have hA := Real.log_le_log (by positivity) h₁
  have hB := Real.log_le_log hz h₂
  simp only [Real.log_pow,Nat.cast_ofNat] at hA hB
  constructor
  · rw [← Real.exp_log (by norm_num : (0:ℝ)<15),extra,Real.exp_le_exp]
    linarith only [hA,mul_le_mul_of_nonneg_right m_bounds.1 hf]
  · rw [← Real.exp_log (by norm_num : (0:ℝ)<17),extra,Real.exp_le_exp]
    linarith only [hB,mul_le_mul_of_nonneg_right m_bounds.2 hf]

theorem ratio {t : ℝ} (ht : 0 < t) :
    a^(m-1:ℝ)/weight (Real.log t) = a^734/t^735 * extra t := by
  have ha := EllipseRef.A_pos
  have hp : a^734 = Real.exp (734*Real.log a) := by
    rw [← Real.exp_log (pow_pos ha 734),Real.log_pow,Nat.cast_ofNat]
  have hq : t^735 = Real.exp (735*Real.log t) := by
    rw [← Real.exp_log (pow_pos ht 735),Real.log_pow,Nat.cast_ofNat]
  rw [Real.rpow_def_of_pos ha,weight,hp,hq,extra,Real.log_div ha.ne' ht.ne',
    ← Real.exp_sub,← Real.exp_sub,← Real.exp_add]
  congr 1
  ring

end
end LowChord.RH
