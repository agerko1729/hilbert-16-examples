import Quartic77.Flow.Base
namespace Full77.ArcSize
open Quartic77.Fixed
theorem prod {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h l (abs_nonneg _) ((abs_nonneg _).trans h)

theorem plus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h l)

theorem minus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add h l)

theorem a0_size : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
theorem a1_size : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
theorem a2_size : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
theorem a3_size : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
theorem a4_size : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
theorem a5_size : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size

theorem m_size : |Chart.m| ≤ 3000 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
theorem m1 : |Chart.m-1| ≤ 3000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
theorem m2 : |Chart.m+3/2| ≤ 3000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]

theorem t0_size : |(Data.t0:ℝ)| ≤ 6 := by exact_mod_cast Data.t0_size
theorem t1_size : |(Data.t1:ℝ)| ≤ 6 := by exact_mod_cast Data.t1_size
theorem t3_size : |(Data.t3:ℝ)| ≤ 6 := by exact_mod_cast Data.t3_size
theorem t5_size : |(Data.t5:ℝ)| ≤ 6 := by exact_mod_cast Data.t5_size
theorem gamma_size : |(Data.gamma:ℝ)| ≤ 1 := by exact_mod_cast Data.gamma_size
end Full77.ArcSize
