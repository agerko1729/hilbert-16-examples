import Quartic75.Exterior.ARRoot

/-! # A bound for the ratio of the annular height to the circle coordinate -/
namespace RingChord.Ratio
open Quartic75 Real
set_option autoImplicit false
noncomputable section
variable {z F : ℝ}

theorem exact_power (hz : 0 < z) : (exp F / z)^Chart.m = kAt F z := by
  rw [div_rpow (exp_pos F).le hz.le,div_eq_iff (rpow_pos_of_pos hz _).ne',mul_comm, power F hz]
  unfold weight
  rw [← exp_mul,mul_comm]

theorem ratio (hz : 0 < z) (hk : 18/1000 ≤ kAt F z) (hh : kAt F z ≤ 15) :
    993/1000 ≤ exp F / z ∧ exp F / z ≤ 1007/1000 := by
  have he : (↑(70*10:ℕ):ℝ) ≤ Chart.m := (by norm_num : (↑(70*10:ℕ):ℝ) ≤ 735).trans Chart.m_bounds.1.le
  have h1 : (993/1000:ℝ)^Chart.m < 18/1000 := by
    calc
      _ ≤ (993/1000:ℝ)^(70*10:ℕ) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
      _ ≤ (62/100:ℝ)^10 := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ < _ := by norm_num
  have h2 : 15 < (1007/1000:ℝ)^Chart.m := by
    calc
      _ < (15/10:ℝ)^10 := by norm_num
      _ ≤ (1007/1000:ℝ)^(70*10:ℕ) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ _ := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le (by norm_num) he
  constructor
  · by_contra! h
    rw [← exact_power hz] at hk
    exact (not_lt_of_ge hk) ((rpow_le_rpow (by positivity) h.le Chart.m_pos.le).trans_lt h1)
  · by_contra! h
    rw [← exact_power hz] at hh
    exact (not_lt_of_ge hh) (h2.trans_le (rpow_le_rpow (by norm_num) h.le Chart.m_pos.le))
end
end RingChord.Ratio
