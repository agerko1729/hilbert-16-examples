import Quartic75.Exterior.EAFormCtrl
import Quartic75.Exterior.EAPolar
import Quartic75.Exterior.EAPolarDeriv
import Quartic75.Exterior.EAShapeSize

/-! # Nonvanishing and local smoothness of the angular return equation -/
namespace Annular75
open Set Function Real
noncomputable section
set_option autoImplicit false

variable {j b : Bool} {s r h : ℝ}
local notation "J" => Icc (1/10^6:ℝ) 6
local notation "E" => Ioo (57/10:ℝ) (hi j)
local notation "D" => Icc (565/100:ℝ) (hi j)

theorem rad_size (hr : r ∈ J) (ht : tile j (V s r) (X j b s r)) : |rad j b s r| ≤ G^22 := by
  have hp := (P_ctrl j).val.size b _ _ ht
  have hu := (T_ctrl j).val.size b _ _ ht
  have hv : |Xr j b s r| ≤ 2*G := by
    cases b
    · exact (Shape.Xrpair j s hr).right
    · exact (Shape.Xrpair j s hr).left
  refine (Cap75.Geom.plus (Cap75.Geom.prod hp (show |-cos s| ≤ 1 by rw [abs_neg]; exact abs_cos_le_one s))
    (Cap75.Geom.prod hu hv)).trans ?_
  calc
    _ ≤ 3*G^21 := by
      have h := mul_le_mul_of_nonneg_left G_one (pow_nonneg G_pos.le 20)
      linarith only [h]
    _ ≤ _ := G_step (by linarith only [G_ten]) 21

private theorem pullback_smooth (ht : tile j (V s r) (X j b s r)) :
    ContDiffAt ℝ 1 (uncurry (rad j b)) (s,r) ∧ ContDiffAt ℝ 1 (uncurry (ang j b)) (s,r) := by
  have hv := (Polar.V_smooth.prodMk (Polar.X_smooth j b)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  let a := fun t : ℝ × ℝ => (V t.1 t.2,X j b t.1 t.2)
  have hP := ((P_ctrl j).smooth b _ _ ht).comp (f:=a) (s,r) hv.contDiffAt
  have hT := ((T_ctrl j).smooth b _ _ ht).comp (f:=a) (s,r) hv.contDiffAt
  have hd : Xr j b = d2 (X j b) := by
    funext x y
    exact (Polar.Xr_der j b x y).deriv.symm
  have he : Xs j b = d1 (X j b) := by
    funext x y
    exact (Polar.Xs_der j b x y).deriv.symm
  have hr : ContDiffAt ℝ 1 (uncurry (Xr j b)) (s,r) := by
    rw [hd]
    exact d2_smooth (Polar.X_smooth j b).contDiffAt
  have hs : ContDiffAt ℝ 1 (uncurry (Xs j b)) (s,r) := by
    rw [he]
    exact d1_smooth (Polar.X_smooth j b).contDiffAt
  have hc : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => -cos z.1) (s,r) := by fun_prop
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.2*sin z.1) (s,r) := by fun_prop
  exact ⟨(hP.mul hc).add (hT.mul hr),(hP.mul hq).add (hT.mul hs)⟩

theorem denom_lower (hr : r ∈ J) (ha : A j b s r ∈ D) : 1/10^8 ≤ Denom j b s r := by
  have ht := shape_est.A_tile hr ha.2
  have he := (Ctrl.rate (j:=j)).val.size b _ _ ht
  have hp := Cap75.Geom.prod he (rad_size hr ht)
  have hs : tiny * G^22 ≤ 1/10^9 := by
    have hu := suppressed (m:=22) (n:=1) (by decide)
    rw [pow_one,mul_comm] at hu
    exact hu.trans (one_div_le_one_div_of_le (by positivity) (G_ge 9 (by decide)))
  unfold Denom
  linarith only [(abs_le.mp (hp.trans hs)).1, shape_est.A_lower hr ha]

theorem denom_pos (hr : r ∈ J) (ha : A j b s r ∈ D) : 0 < Denom j b s r :=
  lt_of_lt_of_le (by norm_num) (denom_lower hr ha)

private theorem R_height_mem (hh : h ∈ E) : A j b s (R j b s h) ∈ D := by
  rw [shape_est.A_R hh]
  exact ⟨by linarith only [hh.1],hh.2.le⟩

theorem R_denom_lower (hh : h ∈ E) : 1/10^8 ≤ Denom j b s (R j b s h) :=
  denom_lower (Ioo_subset_Icc_self (shape_est.R_mem hh)) (R_height_mem hh)

theorem R_denom_pos (hh : h ∈ E) : 0 < Denom j b s (R j b s h) :=
  lt_of_lt_of_le (by norm_num) (R_denom_lower hh)

theorem Num_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 1 (uncurry (Num j b)) (s,r) := by
  have ht := shape_est.A_tile hr ha
  have hA := shape_est.smooth ht
  obtain ⟨hr',hs'⟩ := pullback_smooth ht
  exact (hr'.mul (d1_smooth hA)).sub (hs'.mul (d2_smooth hA))

theorem Denom_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 1 (uncurry (Denom j b)) (s,r) := by
  have ht := shape_est.A_tile hr ha
  exact (d2_smooth (shape_est.smooth ht)).add (contDiffAt_const.mul (pullback_smooth ht).1)

theorem H_smooth (hh : h ∈ E) : ContDiffAt ℝ 1 (uncurry (H j b)) (s,h) := by
  have hr := Ioo_subset_Icc_self (shape_est.R_mem (b:=b) (s:=s) hh)
  have ha := (R_height_mem (b:=b) (s:=s) hh).2
  have hd := (R_denom_pos (b:=b) (s:=s) hh).ne'
  have hu := (Num_smooth hr ha).div (Denom_smooth hr ha) hd
  exact hu.comp (f:=fun z : ℝ × ℝ => (z.1,R j b z.1 z.2)) (s,h)
    (contDiffAt_fst.prodMk (shape_est.R_smooth hh))

#print axioms R_denom_lower
#print axioms H_smooth
end
end Annular75
