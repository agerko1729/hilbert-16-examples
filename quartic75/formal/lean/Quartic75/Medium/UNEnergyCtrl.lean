import Quartic75.Medium.UNEnergyDiff
import Quartic75.Medium.UNFormCtrl

/-! # Uniform estimates for the upper deficit and all partials up to order two -/
namespace Mid75.Upper.Energy
noncomputable section
open Quartic75 Mid75.Upper.Geom

private theorem inva : |-(1/a^2)| ≤ 10^44 := by
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/10^22 by norm_num) a_bounds.1.le 2
  rw [abs_neg]
  exact (Mid75.Geom.divide (show |(1:ℝ)| ≤ 1 by simp) h (by norm_num)).trans (by norm_num)

theorem ctrl (i : Bool) : Ctrl (fun b => D i (B b)) (10^120) := by
  have h : Ctrl (fun b => grad b i) (10^120) :=
    ((Ctrl.const inva).mul (Form.dfi_ctrl i)).mono (by norm_num)
  exact h.congr fun _ _ _ ht => D_B_near ht

theorem ctrl1 : Ctrl (fun b => d1 (B b)) (10^120) := ctrl true
theorem ctrl2 : Ctrl (fun b => d2 (B b)) (10^120) := ctrl false

theorem B0 : B false 0 0 = 0 := by
  have h : F false 0 0 = Chart.T := by
    rw [(unclip tile_zero).2.2]
    simp only [point,add_zero]
    exact Dyadic.Contact.xi_height
  rw [B,h,sub_self,zero_div]

private theorem log_lip {x y : ℝ} (hx : 4/100 ≤ x) (hy : 4/100 ≤ y) :
    |Real.log x-Real.log y| ≤ 25*|x-y| := by
  have half {x y : ℝ} (hx : 4/100 ≤ x) (hy : 4/100 ≤ y) :
      Real.log x-Real.log y ≤ 25*|x-y| := by
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    calc
      _ ≤ x/y-1 := by
        rw [← Real.log_div hx'.ne' hy'.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hx' hy')
      _ = (x-y)/y := by rw [sub_div,div_self hy'.ne']
      _ ≤ |(x-y)/y| := le_abs_self _
      _ ≤ |x-y|/(4/100) := Mid75.Geom.divide (le_refl _) hy (by norm_num)
      _ = _ := by ring
  have h := half hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h],half hx hy⟩

theorem B_lip {b b' : Bool} {X t Y s : ℝ} (h : tile X t) (h' : tile Y s) :
    |B b X t-B b' Y s| ≤ 10^54*(tiny+|X-Y|+|t-s|) := by
  obtain ⟨hq,_,hk,_⟩ := range (b:=b) h
  obtain ⟨hq',_,hk',_⟩ := range (b:=b') h'
  have q := log_lip (by linarith only [hq] : 4/100 ≤ Z X t)
    (by linarith only [hq'] : 4/100 ≤ Z Y s)
  have k := log_lip hk hk'
  have hqL := Form.Z_ctrl.val.lip b b' X t Y s h h'
  have hkL := Form.L_ctrl.val.lip b b' X t Y s h h'
  have hd : 0 ≤ tiny+|X-Y|+|t-s| := by have := tiny_pos; positivity
  have hf : |F b X t-F b' Y s| ≤ 10^10*(tiny+|X-Y|+|t-s|) := by
    rw [F_eq h,F_eq h',show ∀ x y z w : ℝ, x+y/Chart.m-(z+w/Chart.m) =
      (x-z)+(Data.nu:ℝ)*(y-w) by intros; rw [Mid75.Geom.nu_eq]; ring]
    exact (Mid75.Geom.plus q (Mid75.Geom.prod Mid75.Geom.nc k)).trans (by linarith only [hqL,hkL,hd])
  rw [show B b X t-B b' Y s = -(1/a^2)*(F b X t-F b' Y s) by unfold B; ring]
  exact (Mid75.Geom.prod inva hf).trans_eq (by ring)

theorem ctrl0 : Val B (10^120) := by
  refine ⟨by positivity,?_,?_⟩
  · intro b X t h
    have hh := B_lip (b:=b) (b':=false) h tile_zero
    simp only [B0,sub_zero] at hh
    linarith only [hh,(coords h).1,(coords h).2,tiny_small]
  · intro b b' X t Y s h h'
    exact (B_lip h h').trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by have := tiny_pos; positivity))

theorem origin (b : Bool) : |B b 0 0| ≤ 1/10^6 := by
  have h := B_lip (b:=b) (b':=false) tile_zero tile_zero
  simp only [B0,sub_zero,abs_zero,add_zero] at h
  linarith only [h,tiny_le 70 (by decide)]

theorem ctrlB : Ctrl B (10^120) :=
  ⟨fun _ _ _ h => (smooth h).of_le (by norm_num),ctrl0,ctrl1.val,ctrl2.val⟩

#print axioms ctrlB
#print axioms ctrl1
#print axioms ctrl2
end
end Mid75.Upper.Energy
