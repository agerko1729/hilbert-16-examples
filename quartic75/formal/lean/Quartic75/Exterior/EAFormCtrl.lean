import Quartic75.Exterior.EAFormAux
import Quartic75.Exterior.EACoordsCtrl

/-! # The two annular pullbacks have controlled first derivatives -/
namespace Annular75
noncomputable section
set_option autoImplicit false

private theorem basic (j : Bool) : Form.Basic j :=
  ⟨Coords.U_ctrl0 j,Coords.W_ctrl0 j,Coords.x_ctrl0 j⟩

private theorem control {j : Bool} {f g : ℝ → ℝ → ℝ}
    (h : Ctrl j (fun _ => f) G) (k : Ctrl j (fun _ => g) G) :
    Ctrl j (fun b w u => theta b (xCoord j w u) (yCoord j w u) (f w u) (g w u)) (G^20) := by
  have h₁ := Form.form_ctrl (basic j) (dx:=1) (dy:=0) (by norm_num) (by norm_num)
  have h₂ := Form.form_ctrl (basic j) (dx:=0) (dy:=1) (by norm_num) (by norm_num)
  have he : 4*G^17*G+4*G^17*G ≤ G^20 := by
    calc
      _ = 8*G^18 := by ring
      _ ≤ G^19 := G_step (by linarith only [G_ten]) 18
      _ ≤ _ := G_mono (by decide)
  simp only [Form.axes]
  exact ((h₁.mul h).add (h₂.mul k)).mono he

theorem P_ctrl (j : Bool) : Ctrl j (P j) (G^20) :=
  control (Coords.x_ctrl j).ctrl1 (Coords.y_ctrl j).ctrl1

theorem T_ctrl (j : Bool) : Ctrl j (T j) (G^20) :=
  control (Coords.x_ctrl j).ctrl2 (Coords.y_ctrl j).ctrl2

#print axioms P_ctrl
#print axioms T_ctrl
end
end Annular75
