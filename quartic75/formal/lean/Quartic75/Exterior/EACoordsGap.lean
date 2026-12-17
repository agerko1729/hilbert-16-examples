import Quartic75.Exterior.EACoordsBand

/-! # Factorization at the inner edge of the annular chart -/
namespace Annular75.Coords
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u w : ℝ}

theorem Z_gap (_hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    R0 j u-Z j w u = (M-w)*coeff j w u := by
  rw [Z_large hs,coeff,step]
  have hp : M-cut ≠ 0 := by norm_num [M,cut]
  field_simp
  ring

theorem k_factored (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    k j w u = (M-w)*coeff j w u*J j w u := by
  rw [k,lam_gap hw,Z_gap hw hs,J]
  ring

theorem coeff_bounds (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    1 ≤ coeff j w u ∧ coeff j w u ≤ 220 := by
  have h := R0_bounds j u
  have hv := step_nn hs
  have hu := step_le hw.2
  have hb : 0 ≤ R0 j u-M ∧ R0 j u-M ≤ 1 := by
    unfold M; constructor <;> linarith only [h.1,h.2]
  have ha : 0 ≤ 1+step w+(step w)^2 ∧ 1+step w+(step w)^2 ≤ 3 :=
    ⟨by positivity,by nlinarith only [hv,hu]⟩
  unfold coeff
  rw [show M-cut = (14:ℝ)/1000 by norm_num [M,cut]]
  constructor
  · linarith only [mul_nonneg hb.1 ha.1]
  · linarith only [mul_le_mul hb.2 ha.2 ha.1 (by norm_num)]

theorem J_bounds (hw : w ∈ Icc 0 M) :
    1/100 ≤ J j w u ∧ J j w u ≤ 200 := by
  have h := D_bounds (j:=j) (u:=u) hw
  have h0 := D0_bounds j u
  have hp : 0 < D j w u + D0 j u := by linarith only [h.1,h0.1]
  have ha := a_bounds j u
  have hb := lam_bounds (j:=j) (u:=u) hw
  have hc := lam1_bounds j u
  have hd : 0 ≤ lam j w u + lam1 j u := by linarith only [hb.1,hc.1]
  unfold J
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha.1 hd,hb.1,hc.1,h.2,h0.2]
  · linarith only [mul_le_mul_of_nonneg_right ha.2 hd,hb.2,hc.2,h.1,h0.1]

theorem norm_sq (hw : w ∈ Icc 0 M) : U j w u^2+W j w u^2 ≤ 1 := by
  have h := Qid (j:=j) (u:=u) hw
  unfold Aux.Q at h
  linarith only [h,(Z_bounds (j:=j) (u:=u) hw).1]

theorem k_bounds (hw : w ∈ Icc 0 M) : 0 ≤ k j w u ∧ k j w u ≤ 13 := by
  constructor
  · have hp : 0 ≤ lam j w u+lam1 j u := by
      linarith only [(lam_bounds (j:=j) (u:=u) hw).1,(lam1_bounds j u).1]
    exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (a_bounds j u).1)
      (sub_nonneg.mpr (lam_order hw))) hp
  · have h := Kid (j:=j) (u:=u) hw
    change 1-p*U j w u^2-q*W j w u^2 = _ at h
    linarith only [h,norm_sq (j:=j) (u:=u) hw,
      mul_le_mul_of_nonneg_right p_bounds.2.le (sq_nonneg (U j w u)),
      mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg (W j w u)),sq_nonneg (U j w u)]

theorem k_small (hw : w ∈ Icc 0 M) (hs : w ≤ cut) :
    18/1000+(q-p)*(W j w u)^2 ≤ k j w u := by
  rw [k_eq hw,Z_small hs]
  have h := mul_le_mul p_bounds.2.le hs hw.1 (by norm_num)
  unfold cut at h
  linarith only [p_bounds.1,h]

theorem k_lower (ht : tile j w u) : 1/G ≤ k j w u := by
  have hw := tile_strip ht
  rcases le_total w cut with hs|hs
  · have hh := k_small (j:=j) (u:=u) hw hs
    have hd : 0 ≤ q-p := by linarith only [p_bounds.2,q_bounds.1]
    have hf := one_div_le_one_div_of_le (show (0:ℝ)<10^2 by norm_num) (G_ge 2 (by decide))
    linarith only [hh,hf,mul_nonneg hd (sq_nonneg (W j w u))]
  · rw [k_factored hw hs,show 1/G = (100/G)*(1/100) by ring]
    have hh : 100/G ≤ (M-w)*coeff j w u :=
      ht.2.1.trans (le_mul_of_one_le_right (sub_nonneg.mpr hw.2) (coeff_bounds hw hs).1)
    exact mul_le_mul hh (J_bounds hw).1 (by norm_num)
      (le_trans (div_nonneg (by norm_num) G_pos.le) hh)

end
end Annular75.Coords
