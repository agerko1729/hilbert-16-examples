import Quartic75.Low.LOMidSize
import Quartic75.Low.LOAxisBase

/-! # Two exact representations by attenuated ellipse densities -/
namespace LowChord.Mid
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {i : Bool} {F s : ℝ}

theorem b_lt_z (i : Bool) (F s : ℝ) : B i s < Z i F s := by
  rw [Z_eq]
  exact lt_add_of_pos_right _ (div_pos (k_pos ..) (C_pos i))

theorem z_error (i : Bool) (F s : ℝ) : Z i F s - B i s ≤ k i F s := by
  rw [Z_eq,add_sub_cancel_left]
  exact div_le_self (k_pos ..).le (C_one i)

theorem k_eq (i : Bool) (F s : ℝ) : k i F s = (Real.exp F / Z i F s)^Chart.m := by
  rw [Real.div_rpow (Real.exp_pos _).le (Z_pos ..).le,
    eq_div_iff (Real.rpow_pos_of_pos (Z_pos ..) _).ne',mul_comm,weight_eq,weight,← Real.exp_mul,mul_comm]

theorem k_small (hr : Real.exp F ≤ 93/100 * B i s) : k i F s ≤ 1/10^18 := by
  have hz := Z_pos i F s
  have hu : Real.exp F / Z i F s ≤ 93/100 :=
    (div_le_iff₀ hz).mpr (by linarith only [hr,b_lt_z i F s])
  rw [k_eq]
  calc
    _ ≤ (93/100:ℝ)^Chart.m := Real.rpow_le_rpow (by positivity) hu Chart.m_pos.le
    _ ≤ (93/100:ℝ)^(70*10:ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (le_trans (by norm_num) Chart.m_bounds.1.le)
    _ ≤ (1/100:ℝ)^10 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by norm_num

def atten (i : Bool) (F s : ℝ) := C i*Z i F s / (C i*Z i F s + Chart.m*k i F s)

theorem atten_range (i : Bool) (F s : ℝ) : 0 ≤ atten i F s ∧ atten i F s ≤ 1 :=
  ⟨(div_pos (mul_pos (C_pos i) (Z_pos ..)) (den_pos ..)).le,
    (div_le_one (den_pos ..)).mpr (le_add_of_nonneg_right (mul_pos Chart.m_pos (k_pos ..)).le)⟩

theorem A_atten (i : Bool) (F s : ℝ) : A i F s = atten i F s * density i (Z i F s) := by
  unfold A atten density
  field_simp [(Z_pos i F s).ne',(C_pos i).ne',(den_pos i F s).ne']

/-- Applying the mean value theorem before normalization gives a ratio of positive
    powers. The density is evaluated at an intermediate point between the two conics. -/
theorem D_mean (F : ℝ) (hb : 0 < B i s) :
    ∃ y ∈ Ioo (B i s) (Z i F s), D i F s = (y/Z i F s)^Chart.m * density i y := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (P i)
    (fun t => t^(Chart.m-2:ℝ)*H i t) (b_lt_z i F s)
    (P_cont i).continuousOn (fun _ h => P_der i (hb.trans h.1))
  refine ⟨y,hy,?_⟩
  have hp := hb.trans hy.1
  have hc : Z i F s - B i s = k i F s / C i := by rw [Z_eq,add_sub_cancel_left]
  rw [eq_div_iff (sub_pos.mpr (b_lt_z i F s)).ne',hc] at he
  rw [D,← he,← weight_eq i F s,Real.div_rpow hp.le (Z_pos ..).le,density,powers₂ hp]
  field_simp [hp.ne',(C_pos i).ne',(k_pos i F s).ne',(Real.rpow_pos_of_pos (Z_pos i F s) Chart.m).ne']

theorem mean_range {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    0 ≤ (u/v)^Chart.m ∧ (u/v)^Chart.m ≤ 1 := by
  have hp := div_pos hu (hu.trans_le hv)
  exact ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le
    ((div_le_one (hu.trans_le hv)).mpr hv) Chart.m_pos.le⟩

end
end LowChord.Mid
