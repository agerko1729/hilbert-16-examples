import Quartic75.FieldConstants
import Mathlib.Tactic.GCongr

/-!
# Bounds on the six correction columns

The small negative value on the W axis is checked separately.
-/
namespace Quartic75.Data

theorem axisTq_bounds :
    91895282254/100000000000 ≤ axisT q ∧ axisT q ≤ 91895282255/100000000000 := by
  obtain ⟨qm,qp⟩ := q_bounds
  obtain ⟨mm,mp⟩ := m_bounds
  have q0 : 1 < q := by linarith
  have m0 : 0 < m := by linarith
  unfold axisT
  constructor
  · calc
      _ ≤ (73505548893572257/100000000000000:ℚ) * (1253180008666885/100000000000000-1) /
        ((1253180008666886/100000000000000)*(73505548893572258/100000000000000+1)) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (73505548893572258/100000000000000:ℚ) * (1253180008666886/100000000000000-1) /
        ((1253180008666885/100000000000000)*(73505548893572257/100000000000000+1)) := by gcongr
      _ ≤ _ := by norm_num

theorem axisW_neg : axisE q a3 a4 a5 < -3/1000000 := by
  obtain ⟨tm,tp⟩ := axisTq_bounds
  obtain ⟨mm,mp⟩ := m_bounds
  obtain ⟨am,ap⟩ := a3_bounds
  obtain ⟨bm,bp⟩ := a4_bounds
  obtain ⟨fm,fp⟩ := a5_bounds
  have h1 : 0 ≤ axisT q := by linarith
  have h2 : 1 ≤ m := by linarith
  have h3 : 0 ≤ a3 := by linarith
  have h4 : 0 ≤ -a4 := by linarith
  have h5 : 0 ≤ a5 := by linarith
  calc
    _ = (m-1)*a3+axisT q^2*((m+3/2)*a5)-axisT q*m*(-a4) := by unfold axisE; ring
    _ ≤ (73505548893572258/100000000000000-1:ℚ)*(777864424514/100000000000000)+
        (91895282255/100000000000)^2*((73505548893572258/100000000000000+3/2)*
        (914344453909/100000000000000))-
        (91895282254/100000000000)*(73505548893572257/100000000000000)*
        (1687271333595/100000000000000) := by gcongr; linarith
    _ < _ := by norm_num

theorem uU_size : |uU| ≤ 100 := by
  have hm : 1 ≤ m := by linarith [m_bounds.1]
  have h := axisU_pos
  rw [uU, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm), abs_of_pos (by linarith : 0 < axisE p a0 a1 a2)]
  apply (div_le_iff₀ (by linarith)).2
  nlinarith [y5_size, m_bounds.2]

theorem uW_size : |uW| ≤ 100 := by
  have hm : 1 ≤ m := by linarith [m_bounds.1]
  have hy : |y6| ≤ 3/10000000 := by
    rw [abs_le]
    constructor <;> linarith [y6_bounds.1,y6_bounds.2]
  have h := axisW_neg
  rw [uW, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm), abs_of_neg (by linarith : axisE q a3 a4 a5 < 0)]
  apply (div_le_iff₀ (by linarith)).2
  nlinarith [m_bounds.2]

private theorem axis_sizes {k u b f : ℚ} (hk : 1 < k)
    (hu : |u| ≤ 100) (hb : |b| ≤ 6) (hf : |f| ≤ 6) :
    |axisA k u b f| ≤ 9000 ∧ |axisB k u b f| ≤ 9000 ∧ |axisD k u f| ≤ 4500 := by
  have hm : 735 < m := by linarith [m_bounds.1]
  have hm' : m ≤ 736 := by linarith [m_bounds.2]
  obtain ⟨hT,hT'⟩ := axisT_range k hk
  have hv : |u/(k*(m+1))| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < k*(m+1)), div_le_iff₀ (by positivity)]
    nlinarith
  have he1 : |m*b| ≤ 4500 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < m)]
    nlinarith
  have he2 : |(m+3/2)*f| ≤ 4500 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < m+3/2)]
    nlinarith
  have he : |m*b+axisT k*((m+3/2)*f)| ≤ 9000 := by
    calc
      _ ≤ |m*b| + |axisT k*((m+3/2)*f)| := abs_add_le _ _
      _ ≤ 9000 := by
        rw [abs_mul (axisT k), abs_of_pos hT]
        nlinarith
  have hc : |axisC k u b f| ≤ 9000 := by
    rw [axisC, abs_mul]
    exact (mul_le_mul hv he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp : 0 < 2*(m-1) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [axisA, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by linarith : 0 < m-2),
        div_le_iff₀ hp]
    nlinarith
  · rw [axisB, abs_div, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (by linarith : 0 < m),
        div_le_iff₀ hp]
    nlinarith
  · rw [axisD, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    have := mul_le_mul hv he2 (abs_nonneg _) zero_le_one
    linarith

theorem correction_sizes :
    |r0| ≤ 20000 ∧ |r1| ≤ 20000 ∧ |r2| ≤ 20000 ∧
    |s0| ≤ 20000 ∧ |s1| ≤ 20000 ∧ |s2| ≤ 20000 := by
  obtain ⟨hp,hp',_⟩ := parameters
  obtain ⟨hA,hB,hD⟩ := axis_sizes hp uU_size a1_size a2_size
  obtain ⟨hA',hB',hD'⟩ := axis_sizes (hp.trans hp') uW_size a4_size a5_size
  have h1 := y1_size
  have h2 := y2_size
  have h3 := y3_size
  have h4 := y4_size
  simp only [r0,r1,r2,s0,s1,s2,abs_le] at *
  repeat' constructor
  all_goals linarith

end Quartic75.Data
