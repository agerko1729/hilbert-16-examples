import Quartic77.Macro.Levels

namespace Low77
noncomputable section

private theorem exp_range (n : ℕ) :
    (27182/10000:ℝ)^n ≤ Real.exp n ∧ Real.exp n ≤ (2719/1000:ℝ)^n := by
  have hl : (27182/10000:ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hu : Real.exp 1 ≤ (2719/1000:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he : Real.exp (n:ℝ) = (Real.exp 1)^n := by rw [← Real.exp_nat_mul,mul_one]
  rw [he]
  exact ⟨pow_le_pow_left₀ (by norm_num) hl _,pow_le_pow_left₀ (Real.exp_pos _).le hu _⟩

private theorem log_lower {t b : ℝ} (n : ℕ) (ht : 0 < t) (hb : 0 < b)
    (h : 1 ≤ t*((27182/10000:ℝ)^n * (b+1))) :
    -((n:ℝ)+b) ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le ht,Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _),
    Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (exp_range n).1
    (Real.add_one_le_exp b) (by positivity) (Real.exp_pos _).le) ht.le)

private theorem log_upper {t b : ℝ} (n : ℕ) (ht : 0 < t)
    (h : t*(2719/1000:ℝ)^n ≤ 1-b) :
    Real.log t ≤ -((n:ℝ)+b) := by
  rw [Real.log_le_iff_le_exp ht,neg_add_rev,Real.exp_add,Real.exp_neg (n:ℝ),
    ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left (exp_range n).2 ht.le,h,Real.add_one_le_exp (-b)]

theorem log14 : -(45/10:ℝ) ≤ Real.log (14/1000) := by
  have h := log_lower (t:=14/1000) (b:=1/2) 4 (by norm_num) (by norm_num) (by norm_num)
  linarith only [h]

theorem log18 : Real.log (18/1000) ≤ -4 := by
  have h := log_upper (t:=18/1000) (b:=0) 4 (by norm_num) (by norm_num)
  linarith only [h]

theorem log44 : Real.log (44/1000) ≤ -(31/10) := by
  have h := log_upper (t:=44/1000) (b:=1/10) 3 (by norm_num) (by norm_num)
  linarith only [h]

theorem log485 : -(3027/1000:ℝ) ≤ Real.log (485/10000) := by
  have h := log_lower (t:=485/10000) (b:=27/1000) 3 (by norm_num) (by norm_num) (by norm_num)
  linarith only [h]

end
end Low77
