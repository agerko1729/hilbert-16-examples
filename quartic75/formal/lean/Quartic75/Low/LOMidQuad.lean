import Quartic75.Low.LOMidSize

/-! # Bounds for the U density as a quadratic in the reciprocal radius -/
namespace LowChord.Mid
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {z s : ℝ}

private lemma quad0 : 45/100 ≤ coeff0 true ∧ coeff0 true ≤ 46/100 := by
  have ha := mul_le_mul (show 734 ≤ Chart.m-1 by linarith only [Chart.m_bounds.1]) a_range.1
    (by norm_num) (by linarith only [Chart.m_bounds.1])
  have hb := mul_le_mul (show Chart.m-1 ≤ 735 by linarith only [Chart.m_bounds.2]) a_range.2
    (by linarith only [a_range.1]) (by norm_num)
  have hc : 0 < (Data.q:ℝ) := C_pos true
  change _ ≤ (Chart.m-1)*a true/(Data.q:ℝ) ∧ (Chart.m-1)*a true/(Data.q:ℝ) ≤ _
  rw [le_div_iff₀ hc,div_le_iff₀ hc]
  constructor <;> linarith only [ha,hb,q_range.1,q_range.2]

private lemma quad1 : -1 ≤ coeff1 true ∧ coeff1 true ≤ -(98/100) := by
  have ha := mul_le_mul Chart.m_bounds.1.le b_range.1 (by norm_num) Chart.m_pos.le
  have hb := mul_le_mul Chart.m_bounds.2.le b_range.2 (by linarith only [b_range.1]) (by norm_num)
  have hc : 0 < (Data.q:ℝ) := C_pos true
  change _ ≤ Chart.m*b true/(Data.q:ℝ) ∧ Chart.m*b true/(Data.q:ℝ) ≤ _
  rw [le_div_iff₀ hc,div_le_iff₀ hc]
  constructor <;> linarith only [ha,hb,q_range.1,q_range.2]

private lemma quad2 : 53/100 ≤ coeff2 true ∧ coeff2 true ≤ 54/100 := by
  have ha := mul_le_mul (show 736 ≤ Chart.m+3/2 by linarith only [Chart.m_bounds.1]) c_range.1
    (by norm_num) (by linarith only [Chart.m_bounds.1])
  have hb := mul_le_mul (show Chart.m+3/2 ≤ 738 by linarith only [Chart.m_bounds.2]) c_range.2
    (by linarith only [c_range.1]) (by norm_num)
  have hc : 0 < (Data.q:ℝ) := C_pos true
  change _ ≤ (Chart.m+3/2)*c true/(Data.q:ℝ) ∧ (Chart.m+3/2)*c true/(Data.q:ℝ) ≤ _
  rw [le_div_iff₀ hc,div_le_iff₀ hc]
  constructor <;> linarith only [ha,hb,q_range.1,q_range.2]

theorem density_lo (hz : 0 < z) :
    45/100*(1/z)^2 - 1/z + 53/100 ≤ density true z := by
  rw [density_eq true hz]
  linarith only [mul_le_mul_of_nonneg_right quad0.1 (sq_nonneg (1/z)),
    mul_le_mul_of_nonneg_right quad1.1 (one_div_pos.mpr hz).le,quad2.1]

theorem density_lower (hz : 0 < z) : -(1/10) ≤ density true z := by
  nlinarith only [density_lo hz,sq_nonneg (1/z-10/9)]

theorem density_positive (hz : 0 < z) (ht : z ≤ 27/100) : 26/10 ≤ density true z := by
  have hp : 37/10 ≤ 1/z := (le_div_iff₀ hz).mpr (by linarith only [ht])
  nlinarith only [density_lo hz,hp]

theorem density_upper {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hz : r ≤ z) :
    density true z ≤ 46/100*(1/r-1)^2 + 1/10 := by
  have hp := (one_div_pos.mpr (hr.trans_le hz)).le
  have hl : 2 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith only [hr'])
  have hu := one_div_le_one_div_of_le hr hz
  have hb : (1/z-1)^2 ≤ (1/r-1)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/r+1/z-2 by linarith only [hl,hp])]
  rw [density_eq true (hr.trans_le hz)]
  linarith only [hb,hp,mul_le_mul_of_nonneg_right quad0.2 (sq_nonneg (1/z)),
    mul_le_mul_of_nonneg_right quad1.2 hp,quad2.2]

/-- A common pair of parabolas encloses the U-axis conic on all four windows. -/
theorem b_range_u (s : ℝ) :
    92/100-9182/10000*s^2 ≤ B true s ∧ B true s ≤ 921/1000-918/1000*s^2 := by
  have hq : 0 < (Data.q:ℝ) := C_pos true
  have hd : (918/1000:ℝ) ≤ Dyadic.ChordForm.delta/(Data.q:ℝ) ∧
      Dyadic.ChordForm.delta/(Data.q:ℝ) ≤ 9182/10000 := by
    unfold Dyadic.ChordForm.delta
    rw [le_div_iff₀ hq,div_le_iff₀ hq]
    constructor <;> linarith only [p_range.1,p_range.2,q_range.1,q_range.2]
  have ha : (92/100:ℝ) ≤ EllipseRef.A ∧ EllipseRef.A ≤ 921/1000 := by
    have hl : (79/1000:ℝ) ≤ 1/(Data.q:ℝ) := (le_div_iff₀ hq).mpr (by linarith only [q_range.2])
    have hu : (1:ℝ)/(Data.q:ℝ) ≤ 8/100 := (div_le_iff₀ hq).mpr (by linarith only [q_range.1])
    unfold EllipseRef.A
    constructor <;> linarith only [hl,hu]
  rw [show B true s = EllipseRef.A - (Dyadic.ChordForm.delta/(Data.q:ℝ))*s^2 by
    change EllipseRef.zu s = _
    unfold EllipseRef.zu
    ring]
  constructor <;> linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_right hd.1 (sq_nonneg s),
    mul_le_mul_of_nonneg_right hd.2 (sq_nonneg s)]

theorem b_lower_w (s : ℝ) : 2/100 ≤ B false s := by
  have hp : 0 < (Data.p:ℝ) := C_pos false
  have hu : (1:ℝ)/(Data.p:ℝ) ≤ 98/100 := (div_le_iff₀ hp).mpr (by linarith only [p_range.1])
  change _ ≤ EllipseRef.zw s
  unfold EllipseRef.zw EllipseRef.L
  linarith only [hu,div_nonneg (mul_nonneg Dyadic.ChordForm.delta_pos.le (sq_nonneg s)) hp.le]

end
end LowChord.Mid
