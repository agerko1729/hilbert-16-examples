import Quartic75.FieldData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Derived parameters

The last two ordinary controls give shifts of K and an affine
polynomial in each component of the correction to ω. All operations
here take place in the rationals.
-/
namespace Quartic75.Data

def c : ℚ := (1-t^2)/(1+t^2)
def e : ℚ := 2*t/(1+t^2)
def nu : ℚ := 1/m

def axisT (k : ℚ) : ℚ := m*(k-1)/(k*(m+1))
def axisE (k a b f : ℚ) : ℚ :=
  (m-1)*a + axisT k*(m*b + axisT k*((m+3/2)*f))
def uU : ℚ := y5*(m-1) / axisE p a0 a1 a2
def uW : ℚ := y6*(m-1) / axisE q a3 a4 a5

def axisC (k u b f : ℚ) : ℚ :=
  u/(k*(m+1)) * (m*b + axisT k*((m+3/2)*f))
def axisA (k u b f : ℚ) : ℚ := (m-2)*axisC k u b f / (2*(m-1))
def axisB (k u b f : ℚ) : ℚ := -m*axisC k u b f / (2*(m-1))
def axisD (k u f : ℚ) : ℚ := u/(k*(m+1)) * ((m+3/2)*f) / 2

def r0 : ℚ := -y2-y3 + axisB p uU a1 a2 - axisA q uW a4 a5
def r1 : ℚ := y3 - axisD p uU a2 - axisD q uW a5
def r2 : ℚ := -y1
def s0 : ℚ := y2+y3+y4 + axisA p uU a1 a2 - axisB q uW a4 a5
def s1 : ℚ := -y3 + axisD p uU a2 + axisD q uW a5
def s2 : ℚ := y1

theorem parameters : 1 < p ∧ p < q ∧ q < 13 ∧ 1/4 < d ∧
    d < 26/100 ∧ 735 < m ∧ m < 736 ∧ 0 < gamma ∧ gamma < 1 ∧ 0 < t ∧ t < 1 := by
  rcases p_bounds with ⟨hp,hp'⟩
  rcases q_bounds with ⟨hq,hq'⟩
  rcases d_bounds with ⟨hd,hd'⟩
  rcases m_bounds with ⟨hm,hm'⟩
  rcases gamma_bounds with ⟨hg,hg'⟩
  rcases t_bounds with ⟨ht,ht'⟩
  repeat' constructor
  all_goals linarith

theorem unit_rotation : c^2 + e^2 = 1 := by
  unfold c e
  field_simp
  ring

theorem rotation_positive : 0 < c ∧ c < 1 ∧ 0 < e ∧ e < 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,ht'⟩ := parameters
  have hc : 0 < c := div_pos (by nlinarith) (by positivity)
  have he : 0 < e := div_pos (by positivity) (by positivity)
  exact ⟨hc, by nlinarith [unit_rotation], he, by nlinarith [unit_rotation]⟩

theorem nu_pos : 0 < nu := by
  have hm : 0 < m := by linarith [m_bounds.1]
  exact one_div_pos.mpr hm

theorem c_size : |c| ≤ 1 := by rw [abs_of_pos rotation_positive.1]; exact rotation_positive.2.1.le
theorem e_size : |e| ≤ 1 := by
  rw [abs_of_pos rotation_positive.2.2.1]
  exact rotation_positive.2.2.2.le
theorem nu_size : |nu| ≤ 1 := by
  rw [abs_of_pos nu_pos, nu]
  apply (div_le_iff₀ (by linarith [m_bounds.1])).2
  linarith [m_bounds.1]

theorem p_size : |p| ≤ 13 := by
  rw [abs_le]
  constructor <;> linarith [p_bounds.1, p_bounds.2]
theorem q_size : |q| ≤ 13 := by
  rw [abs_le]
  constructor <;> linarith [q_bounds.1, q_bounds.2]
theorem d_size : |d| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [d_bounds.1, d_bounds.2]
theorem gamma_size : |gamma| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [gamma_bounds.1, gamma_bounds.2]
theorem a0_size : |a0| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [a0_bounds.1, a0_bounds.2]
theorem a1_size : |a1| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [a1_bounds.1, a1_bounds.2]
theorem a2_size : |a2| ≤ 6 := by norm_num [a2]
theorem a3_size : |a3| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [a3_bounds.1, a3_bounds.2]
theorem a4_size : |a4| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [a4_bounds.1, a4_bounds.2]
theorem a5_size : |a5| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [a5_bounds.1, a5_bounds.2]
theorem g_size : |g| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [g_bounds.1, g_bounds.2]
theorem t0_size : |t0| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [t0_bounds.1, t0_bounds.2]
theorem t1_size : |t1| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [t1_bounds.1, t1_bounds.2]
theorem t3_size : |t3| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [t3_bounds.1, t3_bounds.2]
theorem t5_size : |t5| ≤ 6 := by
  rw [abs_le]
  constructor <;> linarith [t5_bounds.1, t5_bounds.2]
theorem y1_size : |y1| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y1_bounds.1, y1_bounds.2]
theorem y2_size : |y2| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y2_bounds.1, y2_bounds.2]
theorem y3_size : |y3| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y3_bounds.1, y3_bounds.2]
theorem y4_size : |y4| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y4_bounds.1, y4_bounds.2]
theorem y5_size : |y5| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y5_bounds.1, y5_bounds.2]
theorem y6_size : |y6| ≤ 5 := by
  rw [abs_le]
  constructor <;> linarith [y6_bounds.1, y6_bounds.2]

theorem ordinary_scale_bounds :
    27/(10:ℚ)^23 < ordinaryScale ∧ ordinaryScale < 28/(10:ℚ)^23 := by
  constructor <;> linarith [ordinaryScale_bounds.1, ordinaryScale_bounds.2]

theorem axisT_range (k : ℚ) (hk : 1 < k) : 0 < axisT k ∧ axisT k < 1 := by
  have hm : 0 < m := by linarith [m_bounds.1]
  have h : 0 < k*(m+1) := by positivity
  unfold axisT
  refine ⟨div_pos (mul_pos hm (by linarith)) h, (div_lt_iff₀ h).2 ?_⟩
  nlinarith

theorem axisU_pos : 300 < axisE p a0 a1 a2 := by
  have hm : 735 < m := by linarith [m_bounds.1]
  have ha0 : 48/100 < a0 := by linarith [a0_bounds.1]
  have ha1 : 0 < a1 := by linarith [a1_bounds.1]
  have ht := (axisT_range p parameters.1).1
  have h : 0 < axisT p * (m*a1 + axisT p*((m+3/2)*a2)) := by
    unfold a2
    positivity
  unfold axisE
  nlinarith

end Quartic75.Data
