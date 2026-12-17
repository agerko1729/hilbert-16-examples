import Quartic75.Exterior.EPCoordsBound

/-! # The wall factor and strict margins for the logarithms -/
namespace Peak75.Coords
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j b : Bool}

theorem g_lower (ht : tile j v u) : 4/100 ≤ g v u := by
  have hp := add_pos (w_pos v u) (w0_pos ht.1.le)
  have hu : u-(v-u0) ≤ 1 := by linarith only [le_of_abs_le (u_upper ht),v_gap ht.1.le]
  have hd : (c*p/q)*(u-(v-u0))/(w v u + w0 v) ≤ 32/100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left hu factor.1,factor.2,w0_lower ht.1.le,w_pos v u]
  unfold g
  linarith only [e_bounds.1,hd]

theorem wall_upper (ht : tile true v u) : 1/10 ≤ wall true v u := by
  have hz : 875/1000 ≤ Z v u := ht.2.2
  have hu : u ≤ 36/100 := by nlinarith only [hz,shape v u,wSq_lower ht]
  change _ ≤ -e*u + c*(1*w v u) + d
  linarith only [mul_le_mul_of_nonneg_left hu e_pos.le,
    mul_pos c_pos (w_pos v u),e_bounds.2,d_bounds.1]

theorem wall_lower (ht : tile false v u) :
    -wall false v u = (v-u0+u)*g v u := by
  have hh : w v u ^2 - w0 v ^2 = -(p/q)*(u-(v-u0))*(v-u0+u) := by
    rw [w_sq ht,wall_sq,wSq,wSq]
    ring
  have he : w v u-w0 v = -(p/q)*(u-(v-u0))*(v-u0+u)/(w v u + w0 v) :=
    (eq_div_iff (add_pos (w_pos v u) (w0_pos ht.1.le)).ne').mpr (by linarith only [hh])
  have hc : c*w0 v = d+e*(v-u0) := mul_div_cancel₀ _ c_pos.ne'
  change -(-e*u + c*(-1*w v u)+d) = _
  unfold g
  linear_combination c*he + hc

theorem J_lower (ht : tile j v u) : 1/10^5 ≤ Jlog j b v u := by
  cases j
  · change _ ≤ (v-u0)*g v u / stretch b 1
    apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (stretch_one b).1)).mpr
    linarith only [mul_le_mul (v_gap ht.1.le) (g_lower ht) (by norm_num)
      (show 0 ≤ v-u0 by linarith only [v_gap ht.1.le]),(stretch_one b).2]
  · exact le_trans (by norm_num) (wall_upper ht)

theorem K_lower (ht : tile j v u) : 1/(2*G) ≤ K j b v u := by
  have hh := perturbation (j:=j) (b:=b) (v_range ht) ((u_upper ht).trans (by norm_num))
  unfold K
  linarith only [ht.2.1,le_of_abs_le hh,show 1/G = 2*(1/(2*G)) by ring]

theorem range (ht : tile j v u) :
    1/100 ≤ Z v u ∧ 1/(2*G) ≤ K j b v u ∧ 1/10^5 ≤ Jlog j b v u :=
  ⟨le_trans (by norm_num) (Z_lower ht),K_lower ht,J_lower ht⟩

theorem inside (ht : tile j v u) :
    1/1000 < Z v u ∧ 1/G^2 < K j b v u ∧ 1/10^6 < Jlog j b v u := by
  have hh := range (b:=b) ht
  have hg : 2*G < G^2 := by nlinarith only [G_ten]
  exact ⟨lt_of_lt_of_le (by norm_num) hh.1,
    (one_div_lt_one_div_of_lt (mul_pos (by norm_num) G_pos) hg).trans_le hh.2.1,
    lt_of_lt_of_le (by norm_num) hh.2.2⟩

theorem B_eq (ht : tile j v u) : B j b v u =
    F0 - Real.log (Z v u) - Real.log (K j b v u) / Chart.m - ep b * Real.log (Jlog j b v u) := by
  have hh := inside (b:=b) ht
  simp only [B,max_eq_right ht.1.le,max_eq_right hh.1.le,
    max_eq_right hh.2.1.le,max_eq_right hh.2.2.le]

theorem B_nominal (ht : tile j v u) : B j false v u =
    F0 - Real.log (Z v u) - Real.log (k v) / Chart.m := by
  rw [B_eq ht]
  simp only [K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]

end
end Peak75.Coords
