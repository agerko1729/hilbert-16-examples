import Quartic75.Exterior.EACoordsRC
import Quartic75.Exterior.EACoordsStep

/-! # Arithmetic estimates for both sheets of the annular chart -/
namespace Annular75.Coords
open Quartic75
noncomputable section
set_option autoImplicit false

theorem Z_est (j : Bool) : Bound j (fun _ => Z j) 323 :=
  Bound.w.add (((R0_est j).sub (cst (show |M| ≤ 1 by norm_num [M]))).mul (step_est j))

theorem D_est (j : Bool) : Bound j (fun _ => D j) 655 := by
  have h := ((bOne.sub bd.sq).add (bd.sq.mul (ny_est j).sq)).sub (Z_est j)
  apply h.sqrt
  intro b w u ht
  nlinarith only [D_sq (j:=j) (u:=u) (tile_strip ht),(D_bounds (j:=j) (u:=u) (tile_strip ht)).1]

theorem lam_est (j : Bool) : Bound j (fun _ => lam j) 656 :=
  (bd.mul (ny_est j)).add (D_est j)

theorem x_est (j : Bool) : Bound j (fun _ w u => (point j w u).1) 668 :=
  (lam_est j).mul (nx_est j)

theorem y_est (j : Bool) : Bound j (fun _ w u => (point j w u).2) 669 := by
  have h : |-d| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [d_bounds.1,d_bounds.2]
  exact (cst h).add ((lam_est j).mul (ny_est j))

theorem U_est (j : Bool) : Bound j (fun _ => U j) 671 :=
  (bd.mul be).add ((lam_est j).mul (nu_est j))

theorem W_est (j : Bool) : Bound j (fun _ => W j) 671 := by
  have hc : |-(d*c)| ≤ 1 := by
    rw [abs_neg,abs_mul]
    exact mul_le_one₀ (abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩)
      (abs_nonneg _) (abs_le.mpr ⟨by linarith only [c_bounds.1],by linarith only [c_bounds.2]⟩)
  exact (cst hc).add ((lam_est j).mul (nw_est j))

theorem J_est (j : Bool) : Bound j (fun _ => Jlog j) 666 := by
  have h : Bound j (fun _ _ _ => 4) 1 := Bound.const (by norm_num)
  exact (h.mul (lam_est j)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem k_est (j : Bool) : Bound j (fun _ => k j) 1347 :=
  ((a_est j).mul ((lam_est j).sub (lam0_est j))).mul ((lam_est j).add (lam1_est j))

theorem shift_est (j : Bool) : Bound j (fun _ w u => Aux.shift (U j w u) (W j w u)) 675 := by
  have h : Bound j (fun _ _ _ => (Data.uU:ℝ)) 2 :=
    Bound.const (Cap75.Geom.uU.trans (by norm_num))
  have g : Bound j (fun _ _ _ => (Data.uW:ℝ)) 2 :=
    Bound.const (Cap75.Geom.uW.trans (by norm_num))
  exact (h.mul (U_est j)).add (g.mul (W_est j))

theorem K_est (j : Bool) : Bound j (K j) 1348 :=
  (k_est j).sub (Bound.ep.mul (shift_est j))

end
end Annular75.Coords
