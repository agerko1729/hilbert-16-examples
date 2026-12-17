import Quartic75.Low.RCReadShort
import Quartic75.FieldConstants

/-! # Scaled integers for all inputs to the ellipse reference -/
namespace EllipseRef.Input
open Quartic75
set_option autoImplicit false

def a2 : ℤ := S
def rotD : ℤ := tD^2+tN^2
def c : ℤ := round (tD^2-tN^2) rotD
def e : ℤ := round (2*tN*tD) rotD

private theorem td_pos : 0 < tD := by unfold tD; positivity
private theorem rotD_pos : 0 < rotD := by
  exact add_pos_of_pos_of_nonneg (pow_pos td_pos 2) (sq_nonneg _)

private theorem rotation (u v : ℝ) (hv : 0 < v) :
    (1-(u/v)^2)/(1+(u/v)^2) = (v^2-u^2)/(v^2+u^2) ∧
    2*(u/v)/(1+(u/v)^2) = 2*u*v/(v^2+u^2) := by
  have hp : 0 < v^2+u^2 := by positivity
  constructor <;> field_simp

theorem a2_fit : |(S:ℝ)*(Data.a2:ℝ) - (a2:ℝ)| ≤ 1 := by
  simp only [Data.a2,a2,Rat.cast_one,mul_one,sub_self,abs_zero,zero_le_one]

theorem c_fit : |(S:ℝ)*(Data.c:ℝ) - (c:ℝ)| ≤ 1 := by
  unfold c
  refine round_fit ?_ rotD_pos
  simp only [Data.c,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,
    t_exact,rotD,Int.cast_pow,Int.cast_sub,Int.cast_add]
  exact (rotation _ _ (Int.cast_pos.mpr td_pos)).1

theorem e_fit : |(S:ℝ)*(Data.e:ℝ) - (e:ℝ)| ≤ 1 := by
  unfold e
  refine round_fit ?_ rotD_pos
  simp only [Data.e,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,
    Rat.cast_pow,t_exact,rotD,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
  exact (rotation _ _ (Int.cast_pos.mpr td_pos)).2

#print axioms e_fit
end EllipseRef.Input
