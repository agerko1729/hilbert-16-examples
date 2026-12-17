import Quartic75.Exterior.EACoordsEst

/-! # Estimates for pulling back the energy and the physical differential -/
namespace Annular75.Coords
noncomputable section
set_option autoImplicit false

theorem Z_ctrl (j : Bool) : Ctrl2 j (fun _ => Z j) G :=
  (Z_est j).finish (by decide)

theorem lam_ctrl (j : Bool) : Ctrl2 j (fun _ => lam j) G :=
  (lam_est j).finish (by decide)

theorem x_ctrl (j : Bool) : Ctrl2 j (fun _ w u => (point j w u).1) G :=
  (x_est j).finish (by decide)

theorem y_ctrl (j : Bool) : Ctrl2 j (fun _ w u => (point j w u).2) G :=
  (y_est j).finish (by decide)

theorem U_ctrl (j : Bool) : Ctrl2 j (fun _ => U j) G :=
  (U_est j).finish (by decide)

theorem W_ctrl (j : Bool) : Ctrl2 j (fun _ => W j) G :=
  (W_est j).finish (by decide)

theorem J_ctrl (j : Bool) : Ctrl2 j (fun _ => Jlog j) G :=
  (J_est j).finish (by decide)

theorem K_ctrl (j : Bool) : Ctrl2 j (K j) G :=
  (K_est j).finish (by decide)

theorem x_ctrl0 (j : Bool) : Ctrl j (fun _ w u => (point j w u).1) (10^1000) :=
  (x_est j).first.mono (Bound.power (by decide))

theorem y_ctrl0 (j : Bool) : Ctrl j (fun _ w u => (point j w u).2) (10^1000) :=
  (y_est j).first.mono (Bound.power (by decide))

theorem U_ctrl0 (j : Bool) : Ctrl j (fun _ => U j) (10^1000) :=
  (U_est j).first.mono (Bound.power (by decide))

theorem W_ctrl0 (j : Bool) : Ctrl j (fun _ => W j) (10^1000) :=
  (W_est j).first.mono (Bound.power (by decide))

end
end Annular75.Coords
