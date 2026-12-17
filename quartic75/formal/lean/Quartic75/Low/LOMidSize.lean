import Quartic75.Low.LOMidData
import Quartic75.Low.LOPower
import Quartic75.Late.LLArcBase

/-! # Uniform estimates for the ellipse density and its differences -/
namespace LowChord.Mid
open Quartic75 LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {z v : ℝ}

def coeff0 (i : Bool) := (Chart.m-1)*a i / C i
def coeff1 (i : Bool) := Chart.m*b i / C i
def coeff2 (i : Bool) := (Chart.m+3/2)*c i / C i

theorem density_eq (i : Bool) (hz : 0 < z) :
    density i z = coeff0 i*(1/z)^2 + coeff1 i*(1/z) + coeff2 i := by
  rw [density,H_eq,coeff0,coeff1,coeff2]
  field_simp [hz.ne',(C_pos i).ne']

private lemma ratio (i : Bool) {t w : ℝ} (ht : |t| ≤ 1000) (hw : |w| ≤ 6) :
    |t*w/C i| ≤ 6000 := by
  rw [abs_div,abs_of_pos (C_pos i)]
  exact (div_le_self (abs_nonneg _) (C_one i)).trans ((prod ht hw).trans (by norm_num))

theorem c0_size (i : Bool) : |coeff0 i| ≤ 6000 := by
  apply ratio i m1
  cases i
  · exact a0_size
  · exact a3_size

theorem c1_size (i : Bool) : |coeff1 i| ≤ 6000 := by
  apply ratio i m_size
  cases i
  · exact a1_size
  · exact a4_size

theorem c2_size (i : Bool) : |coeff2 i| ≤ 6000 := by
  apply ratio i m2
  cases i
  · exact a2_size
  · exact a5_size

private lemma reciprocal (hz : 2/100 ≤ z) : |1/z| ≤ 50 := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  rw [abs_of_pos (one_div_pos.mpr hp),div_le_iff₀ hp]
  linarith only [hz]

theorem density_size (i : Bool) (hz : 2/100 ≤ z) : |density i z| ≤ 10^8 := by
  have hu := reciprocal hz
  rw [density_eq i (lt_of_lt_of_le (by norm_num) hz),pow_two]
  exact (plus (plus (prod (c0_size i) (prod hu hu)) (prod (c1_size i) hu))
    (c2_size i)).trans (by norm_num)

theorem density_dist (i : Bool) (hz : 2/100 ≤ z) (hv : 2/100 ≤ v) :
    |density i z - density i v| ≤ 10^10 * |z-v| := by
  have hzp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hvp : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have he : density i z - density i v =
      (coeff0 i*(1/z+1/v) + coeff1 i)*(1/z)*(1/v)*(v-z) := by
    rw [density_eq i hzp,density_eq i hvp]
    field_simp
    ring
  have h1 := reciprocal hz
  have h2 := reciprocal hv
  have hu := prod (prod (plus (prod (c0_size i) (plus h1 h2)) (c1_size i)) h1) h2
  rw [he,abs_mul,abs_sub_comm v z]
  exact mul_le_mul_of_nonneg_right (hu.trans (by norm_num)) (abs_nonneg _)

end
end LowChord.Mid
