import Quartic75.Exterior.EACoordsGap
import Quartic75.Center.CCTile

/-! # Positive margins for both choices of the annular chart -/
namespace Annular75.Coords
open Quartic75 Set
open Cap75.Geom (prod)
noncomputable section
set_option autoImplicit false
variable {w u : ℝ} {j b : Bool}

theorem U_size (hw : w ∈ Icc 0 M) : |U j w u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [norm_sq (j:=j) (u:=u) hw,sq_nonneg (W j w u)]

theorem W_size (hw : w ∈ Icc 0 M) : |W j w u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [norm_sq (j:=j) (u:=u) hw,sq_nonneg (U j w u)]

theorem perturbation (hw : w ∈ Icc 0 M) (_hu : |u| ≤ 1) :
    |ep b * Aux.shift (U j w u) (W j w u)| ≤ 1/(2*G) := by
  have ha : |Aux.shift (U j w u) (W j w u)| ≤ 200 :=
    (Cap75.Geom.plus (prod Cap75.Geom.uU (U_size hw))
      (prod Cap75.Geom.uW (W_size hw))).trans (by norm_num)
  have hs : G*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
  rw [show 1/(2*G) = (1/G)/2 by ring]
  linarith only [prod (Center75.Geom.ep_tiny b) ha,hs,tiny_pos,
    mul_le_mul_of_nonneg_right (G_ge 3 (by decide)) tiny_pos.le]

theorem Jlog_bounds (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    1/100 ≤ Jlog j w u ∧ Jlog j w u ≤ 6 := by
  have h := lam_bounds (j:=j) (u:=u) hw
  have hp : 0 < 1+u^2 := by positivity
  rw [Jlog,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · nlinarith only [h.1,(abs_le.mp hu).1,(abs_le.mp hu).2]
  · linarith only [h.2,sq_nonneg u]

theorem regular (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    |ep b * Real.log (max (1/10^6) (Jlog j w u))| ≤ 1/10^6 := by
  obtain ⟨hl,hr⟩ := Jlog_bounds (j:=j) hw hu
  rw [max_eq_right (le_trans (by norm_num) hl)]
  have hp : 0 < Jlog j w u := lt_of_lt_of_le (by norm_num) hl
  have hd : (Jlog j w u)⁻¹ ≤ 100 := by rw [← one_div,div_le_iff₀ hp]; linarith only [hl]
  have he : |Real.log (Jlog j w u)| ≤ 100 := abs_le.mpr
    ⟨by linarith only [Real.one_sub_inv_le_log_of_pos hp,hd],
      by linarith only [Real.log_le_sub_one_of_pos hp,hr]⟩
  exact (prod (Center75.Geom.ep_tiny b) he).trans (by linarith only [tiny_le 8 (by decide)])

theorem K_lower (ht : tile j w u) : 1/(2*G) ≤ K j b w u := by
  have hh := perturbation (j:=j) (b:=b) (tile_strip ht) ht.2.2
  unfold K
  linarith only [k_lower ht,le_of_abs_le hh,show 1/G = 2*(1/(2*G)) by ring]

theorem Z_lower (ht : tile j w u) : 1/G ≤ Z j w u :=
  le_trans (div_le_div_of_nonneg_right (by norm_num) G_pos.le) (ht.1.trans (Z_strip (tile_strip ht)).1)

theorem range (ht : tile j w u) :
    1/G ≤ Z j w u ∧ 1/(2*G) ≤ K j b w u ∧ 1/100 ≤ Jlog j w u :=
  ⟨Z_lower ht,K_lower ht,(Jlog_bounds (tile_strip ht) ht.2.2).1⟩

theorem inside (ht : tile j w u) :
    1/G^2 < Z j w u ∧ 1/G^2 < K j b w u ∧ 1/10^6 < Jlog j w u := by
  have hh := range (b:=b) ht
  have hg : 2*G < G^2 := by nlinarith only [G_ten]
  exact ⟨(one_div_lt_one_div_of_lt G_pos (by linarith only [hg,G_pos])).trans_le hh.1,
    (one_div_lt_one_div_of_lt (mul_pos (by norm_num) G_pos) hg).trans_le hh.2.1,
    lt_of_lt_of_le (by norm_num) hh.2.2⟩

theorem B_eq (ht : tile j w u) : B j b w u =
    -Real.log (Z j w u) - Real.log (K j b w u) / Chart.m - ep b * Real.log (Jlog j w u) := by
  have hh := inside (b:=b) ht
  simp only [B,clip,min_eq_right (tile_strip ht).2,max_eq_right (tile_strip ht).1,
    max_eq_right hh.1.le,max_eq_right hh.2.1.le,max_eq_right hh.2.2.le]

theorem B_nominal (ht : tile j w u) : B j false w u =
    -Real.log (Z j w u) - Real.log (k j w u) / Chart.m := by
  rw [B_eq ht]
  simp only [K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]

end
end Annular75.Coords
