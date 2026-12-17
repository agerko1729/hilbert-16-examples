import Quartic75.Late.LLData

/-! # Sign and width certificate for one logarithmic turn interval -/

namespace LateChord
noncomputable section
open Set Quartic75
set_option autoImplicit false

def widthMax : Fin 3 → ℝ := ![1/10^39,1/10^46,1/10^64]
def margin : Fin 3 → ℝ := ![1/10^57,1/10^70,1/10^106]

structure Bracket where
  lo : ℝ
  hi : ℝ
  sign : ℝ
  tier : Fin 3
  abs_sign : |sign| = 1
  ordered : lo < hi
  good : ∀ l ∈ Icc lo hi, Good l
  width : hi-lo ≤ widthMax tier
  neg : sign*N lo < -margin tier
  pos : margin tier < sign*N hi

theorem Bracket.good_lo (B : Bracket) : Good B.lo := B.good _ ⟨le_rfl,B.ordered.le⟩
theorem Bracket.good_hi (B : Bracket) : Good B.hi := B.good _ ⟨B.ordered.le,le_rfl⟩

/-- This criterion needs only the difference of the rational turns
    and a lower bound for the smaller exponential. -/
theorem width_of_turn {a b d : ℝ}
    (hd : (Data.q:ℝ) * (r b - r a) ≤ d * tau a) : b-a ≤ d := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (tau_pos a).le
  have he : tau a * Real.exp (b-a) = tau b := by
    rw [tau,← Real.exp_add,add_sub_cancel,tau]
  rw [he] at h
  apply le_of_mul_le_mul_right _ (tau_pos a)
  linarith only [h,hd,qr a,qr b]

theorem ell_width {r₀ r₁ c : ℝ} (he : r₀ < r₁) (ht : 0 < (Data.q:ℝ)*r₀ + 1 - Data.q)
    (hw : (Data.q:ℝ)*(r₁-r₀) ≤ c*((Data.q:ℝ)*r₀ + 1 - Data.q)) :
    Real.log ((Data.q:ℝ)*r₁ + 1 - Data.q) - Real.log ((Data.q:ℝ)*r₀ + 1 - Data.q) ≤ c := by
  have hq : 0 < (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  have ht' : 0 < (Data.q:ℝ)*r₁ + 1 - Data.q := by linarith only [ht,mul_lt_mul_of_pos_left he hq]
  rw [← Real.log_div ht'.ne' ht.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ht' ht)).trans ?_
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ ht).mpr
  linarith only [hw]

end
end LateChord

