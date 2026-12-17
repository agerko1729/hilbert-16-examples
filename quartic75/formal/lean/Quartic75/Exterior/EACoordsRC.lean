import Quartic75.Exterior.EACoordsDir
import Quartic75.Exterior.EACtrlSqrt

/-! # Bounds for the ellipse crossing and its derivatives -/
namespace Annular75.Coords
noncomputable section
set_option autoImplicit false

theorem root_est (j : Bool) : Bound j (fun _ _ u => root j u) 87 := by
  have h := (t_est j).sq.add ((a_est j).mul bk0)
  apply h.sqrt
  intro b w u ht
  nlinarith only [root_sq j u,root_lower j u]

theorem lam0_est (j : Bool) : Bound j (fun _ _ u => lam0 j u) 154 :=
  ((root_est j).add (t_est j)).div (a_est j) (fun _ _ u _ => (a_bounds j u).1)

theorem lam1_est (j : Bool) : Bound j (fun _ _ u => lam1 j u) 154 :=
  ((root_est j).sub (t_est j)).div (a_est j) (fun _ _ u _ => (a_bounds j u).1)

theorem R0_est (j : Bool) : Bound j (fun _ _ u => R0 j u) 310 :=
  ((bOne.sub bd.sq).add (((bTwo.mul bd).mul (ny_est j)).mul (lam0_est j))).sub (lam0_est j).sq

end
end Annular75.Coords
