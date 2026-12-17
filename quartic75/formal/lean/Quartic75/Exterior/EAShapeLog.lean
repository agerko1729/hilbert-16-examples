import Quartic75.Exterior.EACoords
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Two elementary logarithmic estimates on the annular band -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Shape
variable {z h : ℝ}

lemma log6 (hz : cut ≤ z) : -Real.log z ≤ 52/10 := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 1/2^37)
    (show (1:ℝ)/2^37 ≤ cut^5 by norm_num [cut])
  rw [one_div,Real.log_inv,Real.log_pow,Real.log_pow] at hh
  simp only [Nat.cast_ofNat] at hh
  have hl := Real.log_two_lt_d9
  norm_num at hl
  linarith only [hh,hl,Real.log_le_log (by norm_num [cut]) hz]

lemma log30 (hk : 1/10^30 ≤ h) : -Real.log h / Chart.m ≤ 1/10 := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 1/2^100)
    (show (1:ℝ)/2^100 ≤ h from le_trans (by norm_num) hk)
  rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hh
  have hl := Real.log_two_lt_d9
  norm_num at hl
  rw [div_le_iff₀ Chart.m_pos]
  linarith only [hh,hl,Chart.m_bounds.1]

lemma mid_band (hz : cut ≤ z) (hk : 1/10^30 ≤ h) :
    -Real.log z - Real.log h / Chart.m ≤ 53/10 := by
  have hh := log30 hk
  rw [neg_div] at hh
  linarith only [hh,log6 hz]

lemma log_G : 40000 ≤ Real.log G := by
  have h : 2 ≤ Real.log 10 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  rw [G,Real.log_pow,Nat.cast_ofNat]
  linarith only [h]

lemma floor_log (hl : -39008 ≤ Real.log (max (1/G^2) h)) : 10^10/G ≤ h := by
  have hk : 0 < max (1/G^2) h :=
    lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ _)
  have he : Real.log (10^10/G) ≤ Real.log (max (1/G^2) h) := by
    rw [Real.log_div (by norm_num) G_pos.ne',Real.log_pow,Nat.cast_ofNat]
    linarith only [log_G,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),hl]
  have h₁ := (Real.log_le_log_iff (div_pos (by norm_num) G_pos) hk).mp he
  have h₂ : 1/G^2 < 10^10/G := by
    apply (div_lt_div_iff₀ (pow_pos G_pos _) G_pos).2
    nlinarith only [G_ten]
  exact (le_max_iff.mp h₁).resolve_left h₂.not_ge
end Shape

end
end Annular75
