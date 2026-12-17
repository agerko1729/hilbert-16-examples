import Quartic75.Exterior.EPConstants
import Quartic75.Exterior.EPCoordsBase

/-! # Bounds on the common domain of the peak charts -/
namespace Peak75
noncomputable section
open Quartic75
set_option autoImplicit false
variable {v u : ℝ} {j : Bool}

namespace Coords

theorem Z_lower (ht : tile j v u) : 75/1000 ≤ Z v u :=
  le_trans (by cases j <;> norm_num [zmin]) ht.2.2

theorem wSq_lower (ht : tile j v u) : 4/1000 ≤ wSq v u := by
  have h := mul_le_mul_of_nonneg_left (Z_lower ht) p_pos.le
  have hk := (one_div_pos.mpr G_pos).trans_le ht.2.1
  apply le_of_mul_le_mul_left _ (show 0 < q-p by linarith only [q_bounds.1,p_bounds.2])
  rw [radicand]
  linarith only [h,hk,q_bounds.2,p_bounds.2]

theorem u_upper (ht : tile j v u) : |u| ≤ 1 := by
  have hp := shape v u
  rw [abs_le]
  constructor <;> nlinarith only [hp,wSq_lower ht,Z_lower ht]

theorem wSq_upper (ht : tile j v u) : wSq v u ≤ 1 := by
  linarith only [shape v u,Z_lower ht,sq_nonneg u]

theorem v_upper (ht : tile j v u) : v ≤ 22/10 := by
  have h1 := mul_le_mul_of_nonneg_left (wSq_upper ht) q_pos.le
  rw [wSq,mul_div_cancel₀ _ q_pos.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (show u^2 ≤ 1 by linarith only [shape v u,Z_lower ht,wSq_lower ht]) p_pos.le
  have h3 := mul_le_mul_of_nonneg_right a_bounds.1.le (sq_nonneg v)
  unfold k at h1
  nlinarith only [h1,h2,h3,q_bounds.2,p_bounds.2,k0_bounds.2]

theorem v_range (ht : tile j v u) : v ∈ Set.Icc vmin 7 :=
  ⟨ht.1.le,(v_upper ht).trans (by norm_num)⟩

theorem w_unclip (ht : tile j v u) : w v u = Real.sqrt (wSq v u) := by
  rw [w,max_eq_right (le_trans (by norm_num) (wSq_lower ht))]

theorem w_sq (ht : tile j v u) : w v u ^ 2 = wSq v u := by
  rw [w_unclip ht,Real.sq_sqrt (le_trans (by norm_num) (wSq_lower ht))]

theorem W_sq (ht : tile j v u) : W j v u ^ 2 = wSq v u := by
  rw [← sq_abs,W_abs,w_sq ht]

theorem w_bounds (ht : tile j v u) : 6/100 ≤ w v u ∧ w v u ≤ 1 := by
  constructor
  · nlinarith only [w_pos v u,w_sq ht,wSq_lower ht]
  · nlinarith only [w_sq ht,wSq_upper ht]

theorem Qid (ht : tile j v u) : Aux.Q u (W j v u) = Z v u := by
  rw [Aux.Q,W_sq ht]
  linarith only [shape v u]

theorem Kid (ht : tile j v u) : Aux.K u (W j v u) = -k v := by
  rw [Aux.K,W_sq ht,wSq]
  change 1-p*u^2-q*((1-p*u^2+k v)/q) = _
  rw [mul_div_cancel₀ _ q_pos.ne']
  ring

end Coords

theorem tile_base (j : Bool) : tile j v0 0 := by
  refine ⟨vmin_bounds.2.trans (by norm_num [v0]),?_,?_⟩
  · exact (one_div_le_one_div_of_le (by norm_num) (G_ge 3 (by decide))).trans
      (le_trans (by norm_num) kref_bounds.1.le)
  · have he : 0 ≤ 1-p/q := sub_nonneg.mpr
      ((div_le_one Coords.q_pos).mpr (by linarith only [p_bounds.2,q_bounds.1]))
    have h : Z v0 l ≤ Z v0 0 := by unfold Z; linarith only [mul_nonneg he (sq_nonneg l)]
    exact le_trans (by cases j <;> norm_num [zmin]) (Zref_bounds.1.le.trans h)

theorem coords (ht : tile j v u) : |v| ≤ 3 ∧ |u| ≤ 1 := by
  rw [abs_of_pos (lt_trans (by linarith only [vmin_bounds.1]) ht.1)]
  exact ⟨(Coords.v_upper ht).trans (by norm_num),Coords.u_upper ht⟩

end
end Peak75
