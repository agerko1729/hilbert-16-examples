import Quartic75.Exterior.EPFormAux
import Quartic75.Exterior.EPCoordsWC

/-! # Controlling both coefficients of the peak pullback -/
namespace Peak75
noncomputable section
set_option autoImplicit false

private theorem pullback (j : Bool) (hw : Ctrl2 j (fun _ => W j) (10^60)) :
    Ctrl j (P j) (G^20) ∧ Ctrl j (T j) (G^20) := by
  have hc : |c| ≤ 1 := Cap75.Geom.cc.trans (by norm_num)
  have he : |e| ≤ 1 := Cap75.Geom.ec.trans (by norm_num)
  have h1 := Form.form_ctrl hw.ctrl0 he hc
  have h2 := Form.form_ctrl hw.ctrl0 hc (show |-e| ≤ 1 by rwa [abs_neg])
  have hbound : G^11 + 4*G^11*10^60 ≤ G^20 := by
    calc
      _ = (1+4*10^60)*G^11 := by ring
      _ ≤ G^12 := G_step (le_trans (by norm_num) (G_ge 61 (by decide))) 11
      _ ≤ G^20 := G_mono (by decide)
  have hp : P j = fun b v u => Form.form j e c b v u * Wv j v u := by
    funext b v u
    exact Form.P_eq j b v u
  have ht : T j = fun b v u => Form.form j c (-e) b v u + Form.form j e c b v u * Wu j v u := by
    funext b v u
    exact Form.T_eq j b v u
  rw [hp,ht]
  exact ⟨(h1.mul hw.ctrl1).mono ((le_add_of_nonneg_left (pow_nonneg G_pos.le 11)).trans hbound),
    (h2.add (h1.mul hw.ctrl2)).mono hbound⟩

theorem P_ctrl (j : Bool) : Ctrl j (P j) (G^20) := (pullback j (Coords.W_ctrl j)).1
theorem T_ctrl (j : Bool) : Ctrl j (T j) (G^20) := (pullback j (Coords.W_ctrl j)).2

#print axioms P_ctrl
#print axioms T_ctrl
end
end Peak75
