import Quartic75.Exterior.EAEnergyDiff
import Quartic75.Exterior.EAEnergyLogCtrl
import Quartic75.Exterior.EACtrl2

/-! # Control of the annular deficit from that of its log arguments -/
namespace Annular75.Energy
noncomputable section
open Quartic75
set_option autoImplicit false
variable {j : Bool}

theorem cLog {f : FN} (h : Ctrl2 j f (G^3))
    (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) : Ctrl2 j (logf f) (G^14) := by
  obtain ⟨hu,hv,hx,hy⟩ := log_ctrl h.smooth h.ctrl0 h.ctrl1 h.ctrl2 hp
  exact ⟨hu,hv,hx,hy⟩

theorem energy_ctrl (hZ : Ctrl2 j (fun _ => Z j) (G^3)) (hK : Ctrl2 j (K j) (G^3))
    (hJ : Ctrl2 j (fun _ => Jlog j) (G^3)) : Ctrl2 j (B j) (G^20) := by
  have hz := cLog hZ fun b _ _ ht =>
    (one_div_le_one_div_of_le G_pos (show G ≤ 2*G by linarith only [G_pos])).trans
      (Coords.range (b:=b) ht).1
  have hk := cLog hK fun b _ _ ht => (Coords.range (b:=b) ht).2.1
  have hj := cLog hJ fun b _ _ ht =>
    (one_div_le_one_div_of_le (by norm_num) (show 100 ≤ 2*G by linarith only [G_ge 2 (by decide)])).trans
      (Coords.range (b:=b) ht).2.2
  have hm : |Chart.m⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr Chart.m_pos)]
    exact inv_le_one_of_one_le₀ (by linarith only [Chart.m_bounds.1])
  have hn := Ctrl2.const (j:=j) hm
  have he := (Ctrl2.ep (j:=j)).mono (show tiny ≤ 1 by linarith only [tiny_small])
  have hw : G^14+8*1*G^14+8*1*G^14 ≤ G^20 := calc
    _ ≤ 18*G^14 := by linarith only [one_le_pow₀ (n:=14) G_one]
    _ ≤ G^15 := G_step (le_trans (by norm_num) (G_ge 2 (by decide))) 14
    _ ≤ _ := G_mono (by decide)
  have hz' : Ctrl2 j (fun _ x y => -Real.log (Z j x y)) (G^14) := by
    have h0 := Ctrl2.const (j:=j) (show |(0:ℝ)| ≤ 0 by norm_num)
    simpa only [zero_sub,zero_add,logf] using h0.sub hz
  have h : Ctrl2 j (raw j) (G^20) := ((hz'.sub (hn.mul hk)).sub (he.mul hj)).mono hw
  exact h.congr fun _ _ _ ht => unclip ht

#print axioms energy_ctrl
end
end Annular75.Energy
