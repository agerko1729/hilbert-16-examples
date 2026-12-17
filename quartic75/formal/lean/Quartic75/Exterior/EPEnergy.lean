import Quartic75.Exterior.EPEnergyRaw
import Quartic75.Exterior.EPCoordsCtrl

/-! # The full exterior peak deficit has two controlled derivatives -/
namespace Peak75.Energy
noncomputable section
set_option autoImplicit false

theorem all (j : Bool) : Ctrl2 j (B j) (G^20) := by
  have h : G ≤ G^3 := by simpa only [pow_one] using G_mono (m:=1) (n:=3) (by decide)
  exact energy_ctrl ((Coords.Z_ctrl j).mono h) ((Coords.K_ctrl j).mono h)
    ((Coords.J_ctrl j).mono h)

theorem ctrlB (j : Bool) : Ctrl j (B j) (G^20) := (all j).ctrl0
theorem ctrl0 (j : Bool) : Val j (B j) (G^20) := (ctrlB j).val
theorem ctrl1 (j : Bool) : Ctrl j (fun b => d1 (B j b)) (G^20) := (all j).ctrl1
theorem ctrl2 (j : Bool) : Ctrl j (fun b => d2 (B j b)) (G^20) := (all j).ctrl2

#print axioms all
end
end Peak75.Energy
