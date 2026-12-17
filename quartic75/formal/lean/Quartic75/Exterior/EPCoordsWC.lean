import Quartic75.Exterior.EPCoordsCC

/-! # Bounds for both square-root branches through two derivatives -/
namespace Peak75.Coords
open Quartic75 Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

private lemma w_l (j : Bool) : ∀ (_ : Bool) v u, tile j v u → 1/20 ≤ w v u :=
  fun _ _ _ ht => (show (1:ℝ)/20 ≤ 6/100 by norm_num).trans (w_bounds ht).1

private lemma Vnum (j : Bool) : Ctrl j (fun _ v _ => a/q*v) 12 := by
  have h : |a/q| ≤ 1 := by
    rw [abs_of_pos (div_pos a_pos q_pos),div_le_one q_pos]
    linarith only [a_bounds.2,q_bounds.1]
  exact ((Ctrl.const h).mul Ctrl.v).mono (by norm_num)

private lemma Unum (j : Bool) : Ctrl j (fun _ _ u => -p/q*u) 12 := by
  have h : |-p/q| ≤ 1 := by
    rw [neg_div,abs_neg,abs_of_pos (div_pos p_pos q_pos),div_le_one q_pos]
    linarith only [p_bounds.2,q_bounds.1]
  exact ((Ctrl.const h).mul Ctrl.u).mono (by norm_num)

theorem w_ctrl0 (j : Bool) : Ctrl j (fun _ => w) (10^12) := by
  have hf := w_val j
  have hg := hf.inv (k:=20) (by norm_num) (w_l j)
  refine ⟨fun _ _ _ ht => (w_smooth₀ (w_margin ht)).of_le (by norm_num),
    hf.mono (by norm_num),?_,?_⟩
  · exact (((Vnum j).val.mul hg).mono (by norm_num)).congr (fun _ _ _ ht => (wv (w_margin ht)).symm)
  · exact (((Unum j).val.mul hg).mono (by norm_num)).congr (fun _ _ _ ht => (wu (w_margin ht)).symm)

theorem w_ctrl (j : Bool) : Ctrl2 j (fun _ => w) (10^32) := by
  have hf := w_ctrl0 j
  have hg := hf.inv (k:=20) (by norm_num) (w_l j)
  refine ⟨fun _ _ _ ht => w_smooth₀ (w_margin ht),hf.mono (by norm_num),?_,?_⟩
  · refine (((Vnum j).mul hg).mono (by norm_num)).congr ?_
    intro b x y ht
    filter_upwards [w_open (w_margin ht)] with z hz
    exact (wv hz).symm
  · refine (((Unum j).mul hg).mono (by norm_num)).congr ?_
    intro b x y ht
    filter_upwards [w_open (w_margin ht)] with z hz
    exact (wu hz).symm

theorem W_ctrl (j : Bool) : Ctrl2 j (fun _ => W j) (10^60) := by
  have hs : |sgn j| ≤ 1 := by cases j <;> norm_num [sgn]
  exact ((Ctrl2.const hs).mul (w_ctrl j)).mono (by norm_num)

end
end Peak75.Coords
