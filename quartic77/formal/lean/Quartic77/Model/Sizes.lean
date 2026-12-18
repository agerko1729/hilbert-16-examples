import Quartic77.Model.Scale
import Quartic77.Model.Slope

/-!
# Four uniform slope comparisons

For each group the mass of a difference of two rational polynomials
controls the discrepancy at the quadratic contact approximation. The
derivative cost bounds the correction for using the exact contacts.
-/
namespace Quartic77.Chord
open Tangency.IntPoly
set_option exponentiation.threshold 512

inductive Size
  | first | middle | last | large

namespace Size

def short : Size → Bool
  | .large => false
  | _ => true

def n : Size → ℤ
  | .first => 47
  | .middle => 99
  | .last => 331
  | .large => 92

def price : Size → ℤ
  | .first => 4*10^6
  | .middle => 5*10^10
  | .last => 11*10^18
  | .large => 3*10^8

def allowance : Size → ℤ
  | .first => 1
  | .middle => 10^3
  | .last => 10^13
  | .large => 10^9

def wallTab (m : Size) := (wallRow m.short).zoom (kn*m.n) (zoomDen m.short)
def goalTab (m : Size) := (tangentRow m.short).zoom m.n 100
def diffTab (m : Size) := (m.wallTab.mulX (-4*m.n) 100).sub m.goalTab

variable (m : Size)

private theorem price_table : cost m.wallTab.row ≤ m.price*m.wallTab.den := by
  cases m <;> decide +kernel

private theorem mass_table : mass m.diffTab.row*10^9 ≤ m.allowance*m.diffTab.den := by
  cases m <;> decide +kernel

theorem wall_pos : 0 < m.wallTab.den :=
  Table.zoom_pos _ _ _ (wallRow_pos _) (zoomDen_pos _)

theorem goal_pos : 0 < m.goalTab.den :=
  Table.zoom_pos _ _ _ (tangentRow_pos _) (by norm_num)

theorem diff_pos : 0 < m.diffTab.den :=
  Table.sub_pos _ _ (Table.mulX_pos _ _ _ m.wall_pos (by norm_num)) m.goal_pos

noncomputable section

def X := (m.n:ℝ)/100
def H := m.X-1/100
def stretch := κ*speed m.short*m.X
def delta := (6/5)*(rad m.short)^2/(speed m.short*m.X)
def fee := (m.allowance:ℝ)/10^9
def epsilon : Size → ℝ
  | .first => 3/10^7
  | .middle => 1/100
  | .last => 10^6
  | .large => 100
def tol : Size → ℝ
  | .first => 1/10^6
  | .middle => 1/10
  | .last => 10^7
  | .large => 1000

theorem bounds : 0 < m.H ∧ m.H < m.X ∧ speed m.short*m.H < rad m.short ∧
    0 < m.delta ∧ m.H/m.X + m.delta ≤ 1 := by
  cases m <;> norm_num [H,X,n,speed,short,rad,delta]

theorem X_pos : 0 < m.X := m.bounds.1.trans m.bounds.2.1
theorem stretch_pos : 0 < m.stretch := mul_pos (mul_pos κ_pos (speed_pos _)) m.X_pos
theorem price_pos : (0:ℝ) < m.price := by cases m <;> norm_num [price]

theorem errors :
    4 * m.H * (gain m.short * rad m.short * err m.short + m.price * m.delta) + m.fee ≤
      m.epsilon ∧ 0 < m.epsilon ∧ m.epsilon ≤ m.tol/2 ∧ m.epsilon*m.H ≤ m.tol/2 := by
  cases m <;> norm_num [H,X,n,gain,factor,speed,short,rad,err,delta,fee,price,allowance,epsilon,tol]

theorem stretch_error : (rad m.short)^2 ≤ m.delta*m.stretch := by
  have hs := (speed_pos m.short).ne'
  have hx := m.X_pos.ne'
  have he : m.delta*m.stretch = ((6/5)*κ)*(rad m.short)^2 := by
    unfold delta stretch
    field_simp
  rw [he]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [κ_range.1])

theorem wall_val (t : ℝ) :
    m.wallTab.val t = (wallRow m.short).val (10^8*m.stretch*t) := by
  rw [wallTab,Table.zoom_val _ _ _ _ (zoomDen_pos _),zoom_scale]
  unfold stretch X; congr 1; ring

theorem wall_odd (t : ℝ) : m.wallTab.val (-t) = -m.wallTab.val t := by
  rw [wall_val,wall_val,mul_neg,wallRow_odd]

theorem diff_val (t : ℝ) :
    m.diffTab.val t = -4*(m.X*t)*m.wallTab.val t - deriv (shape m.short) (m.X*t) := by
  rw [diffTab,Table.sub_val _ _ _ (Table.mulX_pos _ _ _ m.wall_pos (by norm_num)) m.goal_pos,
    Table.mulX_val,goalTab,Table.zoom_val _ _ _ _ (by norm_num),(shape_deriv _ _).deriv]
  unfold X
  push_cast
  ring

theorem goal_error {t : ℝ} (ht : |t| ≤ 1) :
    |-4*(m.X*t)*m.wallTab.val t - deriv (shape m.short) (m.X*t)| ≤ m.fee := by
  have h := Table.bound _ _ _ m.diff_pos (by norm_num : (0:ℤ) < 10^9) m.mass_table ht
  simpa only [diff_val,fee,Int.cast_pow,Int.cast_ofNat] using h

theorem wall_diff {t v : ℝ} (ht : |t| ≤ 1) (hv : |v| ≤ 1) :
    |m.wallTab.val t - m.wallTab.val v| ≤ (m.price:ℝ)*|t-v| :=
  Table.lipschitz _ _ m.wall_pos m.price_table ht hv

end
end Size
end Quartic77.Chord
