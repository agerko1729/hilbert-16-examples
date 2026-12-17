import Quartic75.Exterior.EACtrlBound
import Quartic75.Exterior.EACoords

/-! # Bounds on the direction and ellipse coefficients -/
namespace Annular75.Coords
noncomputable section
open Quartic75
set_option autoImplicit false
variable {j : Bool}

lemma cst {z : ℝ} (hz : |z| ≤ 1) : Bound j (fun _ _ _ => z) 0 :=
  Bound.const (by simpa only [pow_zero] using hz)

lemma be : Bound j (fun _ _ _ => e) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [e_bounds.1,e_bounds.2]

lemma bc : Bound j (fun _ _ _ => c) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [c_bounds.1,c_bounds.2]

lemma bd : Bound j (fun _ _ _ => d) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [d_bounds.1,d_bounds.2]

lemma bp : Bound j (fun _ _ _ => p) 1 := by
  apply Bound.const
  rw [abs_le]
  constructor <;> linarith only [p_bounds.1,p_bounds.2]

lemma bq : Bound j (fun _ _ _ => q) 2 := by
  apply Bound.const
  rw [abs_le]
  constructor <;> linarith only [q_bounds.1,q_bounds.2]

lemma bk0 : Bound j (fun _ _ _ => k0) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [k0_bounds.1,k0_bounds.2]

lemma bOne : Bound j (fun _ _ _ => 1) 0 := cst (by norm_num)
lemma bTwo : Bound j (fun _ _ _ => 2) 1 := Bound.const (by norm_num)
lemma bSign : Bound j (fun _ _ _ => sgn j) 0 := cst (by cases j <;> norm_num [sgn])
lemma bDen : Bound j (fun _ _ u => 1+u^2) 2 := bOne.add Bound.u.sq

theorem nx_est (j : Bool) : Bound j (fun _ _ u => nx j u) 11 := by
  have h : Bound j (fun _ _ _ => -2) 1 := Bound.const (by norm_num)
  exact (bSign.mul (h.mul Bound.u)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem ny_est (j : Bool) : Bound j (fun _ _ u => ny j u) 11 := by
  exact (bSign.mul (bOne.sub Bound.u.sq)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem nu_est (j : Bool) : Bound j (fun _ _ u => nu j u) 13 :=
  (bc.mul (nx_est j)).sub (be.mul (ny_est j))

theorem nw_est (j : Bool) : Bound j (fun _ _ u => nw j u) 13 :=
  (be.mul (nx_est j)).add (bc.mul (ny_est j))

theorem a_est (j : Bool) : Bound j (fun _ _ u => a j u) 31 :=
  (bp.mul (nu_est j).sq).add (bq.mul (nw_est j).sq)

theorem t_est (j : Bool) : Bound j (fun _ _ u => t j u) 19 :=
  bd.mul (((bq.mul bc).mul (nw_est j)).sub ((bp.mul be).mul (nu_est j)))

end
end Annular75.Coords
