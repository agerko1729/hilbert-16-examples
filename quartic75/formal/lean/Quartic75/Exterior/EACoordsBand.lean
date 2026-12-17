import Quartic75.Exterior.EACoordsRoot
import Quartic75.Exterior.EATile

/-! # The radial interpolation from the outer circle to the ellipse -/
namespace Annular75.Coords
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u w : ℝ}

theorem step_le (hw : w ≤ M) : step w ≤ 1 :=
  (div_le_one (by norm_num [M,cut] : 0 < M-cut)).mpr (sub_le_sub_right hw _)

theorem step_nn (hw : cut ≤ w) : 0 ≤ step w :=
  div_nonneg (sub_nonneg.mpr hw) (by norm_num [M,cut])

theorem Z_small (hw : w ≤ cut) : Z j w u = w := by
  have h : step w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by norm_num [M,cut])
  simp only [Z,stretch_nominal,max_eq_right h,zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero]

theorem Z_large (hw : cut ≤ w) : Z j w u = w + (R0 j u - M)*(step w)^3 := by
  simp only [Z,stretch_nominal,max_eq_left (step_nn hw)]

theorem Z_strip (hw : w ∈ Icc 0 M) : w ≤ Z j w u ∧ Z j w u ≤ R0 j u := by
  have hp : 0 ≤ R0 j u - M := by unfold M; linarith only [(R0_bounds j u).1]
  have hn : 0 ≤ max (step w) 0 := le_max_right _ _
  have hl : 0 ≤ (max (step w) 0)^3 := pow_nonneg hn _
  have hu : (max (step w) 0)^3 ≤ 1 := pow_le_one₀ hn (max_le (step_le hw.2) (by norm_num))
  rw [Z,stretch_nominal]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp hl),by linarith only [mul_le_of_le_one_right hp hu,hw.2]⟩

theorem Z_bounds (hw : w ∈ Icc 0 M) : 0 ≤ Z j w u ∧ Z j w u ≤ 1 :=
  ⟨hw.1.trans (Z_strip hw).1,((Z_strip hw).2.trans (R0_bounds j u).2).trans (by norm_num)⟩

theorem D_sq (hw : w ∈ Icc 0 M) : D j w u ^2 = 1-d^2+d^2*(ny j u)^2-Z j w u := by
  apply Real.sq_sqrt
  linarith only [(Z_strip (j:=j) (u:=u) hw).2,D0_sq j u,sq_nonneg (D0 j u)]

theorem D_order (hw : w ∈ Icc 0 M) : D0 j u ≤ D j w u := by
  have hp : 0 ≤ D j w u := Real.sqrt_nonneg _
  nlinarith only [(Z_strip (j:=j) (u:=u) hw).2,D0_sq j u,D_sq (j:=j) (u:=u) hw,hp]

theorem D_bounds (hw : w ∈ Icc 0 M) : 1/10 ≤ D j w u ∧ D j w u ≤ 1 := by
  refine ⟨(D0_bounds j u).1.trans (D_order hw),?_⟩
  nlinarith only [(Z_bounds (j:=j) (u:=u) hw).1,base_upper j u,D_sq (j:=j) (u:=u) hw]

theorem lam_order (hw : w ∈ Icc 0 M) : lam0 j u ≤ lam j w u := by
  have h := D_order (j:=j) (u:=u) hw
  unfold D0 at h
  unfold lam
  linarith only [h]

theorem lam_bounds (hw : w ∈ Icc 0 M) : 2/100 ≤ lam j w u ∧ lam j w u ≤ 13/10 := by
  refine ⟨(lam0_bounds j u).1.trans (lam_order hw),?_⟩
  unfold lam
  linarith only [mul_le_mul_of_nonneg_left (le_of_abs_le (ny_bound j u))
    (show 0 ≤ d by linarith only [d_bounds.1]),d_bounds.2,(D_bounds (j:=j) (u:=u) hw).2]

theorem lam_gap (hw : w ∈ Icc 0 M) :
    lam j w u-lam0 j u = (R0 j u-Z j w u)/(D j w u + D0 j u) := by
  have hp : D j w u+D0 j u ≠ 0 := by linarith only [(D_bounds (j:=j) (u:=u) hw).1,(D0_bounds j u).1]
  rw [eq_div_iff hp,show lam j w u-lam0 j u = D j w u-D0 j u by unfold lam D0; ring]
  linarith only [D_sq (j:=j) (u:=u) hw,D0_sq j u]

theorem Qid (hw : w ∈ Icc 0 M) : Aux.Q (U j w u) (W j w u) = Z j w u := by
  have h := radial_sq j u (lam j w u)
  change U j w u^2 + W j w u^2 = _ at h
  unfold Aux.Q
  unfold lam at h
  linarith only [h,D_sq (j:=j) (u:=u) hw]

theorem Kid (_hw : w ∈ Icc 0 M) : Aux.K (U j w u) (W j w u) = -k j w u := by
  rw [k,factor,← ellipse_poly]
  change 1-p*(U j w u)^2-q*(W j w u)^2 = -(p*(U j w u)^2+q*(W j w u)^2-1)
  ring

theorem k_eq (hw : w ∈ Icc 0 M) : k j w u = p-1-p*Z j w u+(q-p)*(W j w u)^2 := by
  rw [← Qid hw,Aux.Q]
  have hh := Kid (j:=j) (u:=u) hw
  change 1-p*U j w u^2-q*W j w u^2 = _ at hh
  linarith only [hh]

end
end Annular75.Coords
