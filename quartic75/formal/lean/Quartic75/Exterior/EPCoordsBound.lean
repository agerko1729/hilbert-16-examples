import Quartic75.Exterior.EPTile
import Quartic75.Center.CCTile

/-! # Bounds before the level condition removes the clips -/
namespace Peak75.Coords
open Quartic75 Set
open Cap75.Geom (prod plus minus)
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j b : Bool}

theorem v_gap (hv : vmin ≤ v) : 1/100 ≤ v-u0 := by
  linarith only [hv,vmin_bounds.1,u0_bounds.2]

theorem w0_lower (hv : vmin ≤ v) : 25/100 ≤ w0 v := by
  unfold w0
  apply (le_div_iff₀ c_pos).mpr
  linarith only [c_bounds.2,d_bounds.1,
    mul_nonneg e_pos.le (show 0 ≤ v-u0 by linarith only [v_gap hv])]

theorem factor : 0 ≤ c*p/q ∧ c*p/q ≤ 8/100 := by
  refine ⟨(div_pos (mul_pos c_pos p_pos) q_pos).le,(div_le_iff₀ q_pos).mpr ?_⟩
  linarith only [mul_le_mul c_bounds.2.le p_bounds.2.le p_pos.le (by norm_num),q_bounds.1]

theorem k_upper (hv : v ∈ Icc vmin 7) : k v ≤ 150 := by
  unfold k
  nlinarith only [mul_le_mul_of_nonneg_right a_bounds.2.le (sq_nonneg v),
    hv.1,hv.2,vmin_bounds.1,k0_bounds.1]

theorem w_upper (hv : v ∈ Icc vmin 7) (u : ℝ) : w v u ≤ 4 := by
  have hw : wSq v u ≤ 16 := (div_le_iff₀ q_pos).mpr
    (by linarith only [k_upper hv,mul_nonneg p_pos.le (sq_nonneg u),q_bounds.1])
  unfold w
  exact (Real.sqrt_le_sqrt (max_le (by norm_num) hw)).trans (by norm_num)

theorem perturbation (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    |ep b * Aux.shift u (W j v u)| ≤ 1/(2*G) := by
  have hw : |W j v u| ≤ 4 := by rw [W_abs]; exact w_upper hv u
  have ha : |Aux.shift u (W j v u)| ≤ 10^6 :=
    (plus (prod Cap75.Geom.uU hu) (prod Cap75.Geom.uW hw)).trans (by norm_num)
  have hs : G*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
  rw [show 1/(2*G) = (1/G)/2 by ring]
  linarith only [prod (Center75.Geom.ep_tiny b) ha,hs,tiny_pos,
    mul_le_mul_of_nonneg_right (G_ge 7 (by decide)) tiny_pos.le]

theorem j_upper (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    Jlog j b v u ≤ 10^6 := by
  cases j
  · have hp : 0 < w v u+w0 v := add_pos (w_pos _ _) (w0_pos hv.1)
    have h1 : -(6000:ℝ) ≤ (c*p/q)*(u-(v-u0)) := by
      have h := mul_le_mul_of_nonneg_left
        (show -(6000:ℝ) ≤ u-(v-u0) by linarith only [hv.2,(abs_le.mp hu).1,u0_bounds.1]) factor.1
      linarith only [h,factor.2]
    have h2 : -(24000:ℝ) ≤ (c*p/q)*(u-(v-u0))/(w v u+w0 v) :=
      (le_div_iff₀ hp).mpr (by linarith only [w0_lower hv.1,w_pos v u,h1])
    have h3 : g v u ≤ 25000 := by unfold g; linarith only [h2,e_bounds.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ v-u0 by linarith only [v_gap hv.1])
    change (v-u0)*g v u / stretch b 1 ≤ _
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (stretch_one b).1)).mpr
    linarith only [h4,hv.2,u0_bounds.1,(stretch_one b).1]
  · change -e*u+c*(1*w v u)+d ≤ _
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 e_pos.le,
      mul_le_mul_of_nonneg_left (w_upper hv u) c_pos.le,e_bounds.2,c_bounds.2,d_bounds.2]

theorem regular (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    |ep b * Real.log (max (1/10^6) (Jlog j b v u))| ≤ 1/10^6 := by
  let t := max (1/10^6) (Jlog j b v u)
  have hl : 1/10^6 ≤ t := le_max_left _ _
  have hr : t ≤ 10^6 := max_le (by norm_num) (j_upper hv hu)
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) hl
  have hd : t⁻¹ ≤ 10^6 := by rw [← one_div,div_le_iff₀ hp]; linarith only [hl]
  have he : |Real.log t| ≤ 10^6 := abs_le.mpr
    ⟨by linarith only [Real.one_sub_inv_le_log_of_pos hp,hd],
      by linarith only [Real.log_le_sub_one_of_pos hp,hr]⟩
  exact (prod (Center75.Geom.ep_tiny b) he).trans (by linarith only [tiny_le 12 (by decide)])

end
end Peak75.Coords
