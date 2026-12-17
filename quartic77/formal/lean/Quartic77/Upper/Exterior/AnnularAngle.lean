import Quartic77.Upper.Exterior.AnnularSpot

/-! # Inverting the angular fan arbitrarily near either end of the cut -/
namespace Annular77.Access
open Quartic77.Fixed Quartic77.Upper Set
open Detect (Spot)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {F x y u w : ℝ}

private theorem odd (z : ℝ) : fan true (-z)= -fan true z := by
  unfold fan plus minus
  rw [←sub_eq_add_neg,sub_neg_eq_add,add_comm (stretch true (1-z))]
  ring

private theorem last : 1-(fan true 5)^2 ≤ 8*stretch true (-4) := by
  have hp := Fan.sum_pos true 5
  have hm : minus true 5 = stretch true (-4) := by norm_num [minus]
  have he : 1-fan true 5=2*minus true 5/(plus true 5+minus true 5) := by
    unfold fan
    field_simp
    ring
  have hb : 1-fan true 5 ≤ 4*minus true 5 := by
    rw [he,div_le_iff₀ hp]
    have hn : 0 ≤ minus true 5 := (stretch_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (Fan.sum_lower true 5) hn]
  rw [hm] at hb
  linarith only [hb,sq_nonneg (fan true 5-1)]

private theorem last_log : eps*Real.log (16*stretch true (-4)) < -31 := by
  have ht := stretch_eq (-4)
  have hp := stretch_pos (-4)
  rw [Center77.eta,Real.log_div hp.ne' eps_pos.ne'] at ht
  rw [Real.log_mul (by norm_num) hp.ne']
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)) eps_pos.le
  linarith only [ht,hp,hu,(abs_le.mp Detect.Ray.wall_offset).2,Full77.Touch.e1]

private theorem wall_le (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    |Aux.L (point j w u).2| ≤ 2*(1-u^2) := by
  have hs := (Coords.lam_bounds (j:=j) (u:=u) hw)
  have ht : 0 ≤ 1-u^2 := by nlinarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hp : 0 ≤ lam j w u := by linarith only [hs.1]
  have hf : |sgn j|=1 := by cases j <;> norm_num [sgn]
  have hD : 1 ≤ 1+u^2 := le_add_of_nonneg_right (sq_nonneg _)
  change |-d+lam j w u*ny j u+d| ≤ _
  rw [show -d+lam j w u*ny j u+d = lam j w u*ny j u by ring,
    ny,abs_mul,abs_of_nonneg hp,abs_div,abs_mul,hf,one_mul,abs_of_nonneg ht,
    abs_of_pos (zero_lt_one.trans_le hD)]
  exact mul_le_mul (by linarith only [hs.2])
    (div_le_self ht hD) (div_nonneg ht (zero_le_one.trans hD)) (by norm_num)

theorem angle (h : Spot F x y) (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1)
    (he : point j w u=(x,y)) : ∃ z, |z| ≤ 5 ∧ fan true z=u := by
  have ht : |u| ≤ fan true 5 := by
    by_contra! hn
    have hf : 0 ≤ fan true 5 := by
      rw [←Fan.zero true]
      exact Fan.mono.monotone (by norm_num)
    have hv := pow_le_pow_left₀ hf hn.le 2
    rw [sq_abs] at hv
    have hl := wall_le (j:=j) hw hu
    rw [he] at hl
    have hh : |Aux.L y| ≤ 16*stretch true (-4) := by
      change |Aux.L y| ≤ _ at hl
      linarith only [last,hl,hv]
    have hb := Real.log_le_log (abs_pos.mpr h.off) hh
    exact (not_lt_of_ge (lower_wall h)) ((mul_le_mul_of_nonneg_left hb eps_pos.le).trans_lt last_log)
  have hz : u ∈ Icc (fan true (-5)) (fan true 5) := by rw [odd]; exact abs_le.mp ht
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc (show (-5:ℝ) ≤ 5 by norm_num)
    (Fan.smooth true).continuous.continuousOn hz
  exact ⟨z,abs_le.mpr hz,heq⟩

end
end Annular77.Access
