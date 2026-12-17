import Quartic75.Center.CCEnergyPlane
import Quartic75.Center.CCFormCtrl

/-! # Value and derivative bounds for the two central deficits -/
namespace Center75.Energy
noncomputable section
open Quartic75 Center75.Geom

theorem ctrl (j i : Bool) : Ctrl j (fun b => D i (B j b)) (G^12) := by
  have hs : |-(tau j i)| ≤ 1 := by cases i <;> cases j <;> norm_num [tau,sgn]
  have hc : 4*1*G^10 ≤ G^12 := by
    rw [mul_one]
    exact (G_step (le_trans (by norm_num) G_ten) 10).trans (G_mono (by decide))
  have h : Ctrl j (fun b => grad j b i) (G^12) :=
    ((Ctrl.const (j:=j) hs).mul (Form.dfi_ctrl j i)).mono hc
  exact h.congr fun _ _ _ ht => D_B_near ht

theorem ctrl1 (j : Bool) : Ctrl j (fun b => d1 (B j b)) (G^12) := ctrl j true
theorem ctrl2 (j : Bool) : Ctrl j (fun b => d2 (B j b)) (G^12) := ctrl j false

private theorem log_lip {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : |x⁻¹| ≤ G^4) (hv : |y⁻¹| ≤ G^4) (hd : |x-y| ≤ G^1*d) :
    |Real.log x-Real.log y| ≤ G^5*d := by
  have half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : |y⁻¹| ≤ G^4)
      (hd : |x-y| ≤ G^1*d) : Real.log x-Real.log y ≤ G^5*d := calc
    _ ≤ (x-y)/y := tangent hy hx
    _ ≤ |(x-y)*y⁻¹| := by rw [div_eq_mul_inv]; exact le_abs_self _
    _ ≤ G^1*d*G^4 := Cap75.Geom.prod hd hv
    _ = _ := by ring
  have h := half hy hx hu (by rwa [abs_sub_comm])
  exact abs_le.mpr ⟨by linarith only [h],half hx hy hv hd⟩

theorem B_lip {j b b' : Bool} {X t Y s : ℝ} (h : tile j X t) (h' : tile j Y s) :
    |B j b X t-B j b' Y s| ≤ G^6*(tiny+|X-Y|+|t-s|) := by
  have q := log_lip (Zpos h) (Zpos h')
    (Form.inv_Z_ctrl.val.size b X t h) (Form.inv_Z_ctrl.val.size b' Y s h')
    ((Form.Z_ctrl j).val.lip b b' X t Y s h h')
  have k := log_lip (Lpos (b:=b) h) (Lpos (b:=b') h')
    (Form.inv_L_ctrl.val.size b X t h) (Form.inv_L_ctrl.val.size b' Y s h')
    ((Form.L_ctrl j).val.lip b b' X t Y s h h')
  have hd : 0 ≤ tiny+|X-Y|+|t-s| := by have := tiny_pos; positivity
  rw [show B j b X t-B j b' Y s = -(F j b X t-F j b' Y s) by unfold B; ring,abs_neg,
    F_eq h,F_eq h',show ∀ x y z w : ℝ, x+y/Chart.m-(z+w/Chart.m) =
      (x-z)+(Data.nu:ℝ)*(y-w) by intros; rw [Cap75.Geom.nu_eq]; ring]
  refine (Cap75.Geom.plus q (Cap75.Geom.prod Cap75.Geom.nc k)).trans ?_
  have hp := G_step (show 1+2/1000 ≤ G from le_trans (by norm_num) G_ten) 5
  convert mul_le_mul_of_nonneg_right hp hd using 1
  ring

theorem ctrl0 (j : Bool) : Val j (B j) (G^12) := by
  refine ⟨pow_nonneg G_pos.le _,?_,?_⟩
  · intro b X t h
    have hh := B_lip (b:=b) (b':=false) h (tile_zero j)
    simp only [B0,sub_zero] at hh
    have hd : tiny+|X|+|t| ≤ 4 := by linarith only [(coords h).1,(coords h).2,tiny_small]
    calc
      _ ≤ G^6*4 := hh.trans (mul_le_mul_of_nonneg_left hd (pow_nonneg G_pos.le _))
      _ = 4*G^6 := mul_comm _ _
      _ ≤ G^7 := G_step (le_trans (by norm_num) G_ten) 6
      _ ≤ _ := G_mono (by decide)
  · intro b b' X t Y s h h'
    exact (B_lip h h').trans
      (mul_le_mul_of_nonneg_right (G_mono (by decide)) (by have := tiny_pos; positivity))

theorem ctrlB (j : Bool) : Ctrl j (B j) (G^12) :=
  ⟨fun _ _ _ h => (smooth h).of_le (by norm_num),ctrl0 j,(ctrl1 j).val,(ctrl2 j).val⟩

#print axioms ctrlB
#print axioms ctrl1
#print axioms ctrl2
end
end Center75.Energy
