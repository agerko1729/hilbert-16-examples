import Quartic75.Exterior.EPCoordsWC
import Quartic75.Exterior.EPCtrlInv2

/-! # Uniform comparison of all logarithm arguments on the peak charts -/
namespace Peak75.Coords
open Quartic75 Function Filter
noncomputable section
set_option autoImplicit false

theorem shift_ctrl (j : Bool) : Ctrl2 j (fun _ v u => Aux.shift u (W j v u)) (10^64) := by
  have h := ((Ctrl2.const Cap75.Geom.uU).mul Ctrl2.u).add ((Ctrl2.const Cap75.Geom.uW).mul (W_ctrl j))
  exact h.mono (by norm_num)

theorem K_ctrl (j : Bool) : Ctrl2 j (K j) G := by
  have h := (k_ctrl j).sub ((Ctrl2.ep.mono (show tiny ≤ 1 from tiny_small.trans (by norm_num))).mul
    (shift_ctrl j))
  exact h.mono (le_trans (by norm_num) (G_ge 66 (by decide)))

private lemma gap (j : Bool) : Ctrl2 j (fun _ v _ => v-u0) 4 := by
  have hh : |u0| ≤ 1 := abs_le.mpr ⟨by linarith only [u0_bounds.1],by linarith only [u0_bounds.2]⟩
  exact (Ctrl2.v.sub (Ctrl2.const hh)).mono (by norm_num)

private lemma cs : |c| ≤ 1 := by rw [abs_of_pos c_pos]; linarith only [c_bounds.2]
private lemma es : |e| ≤ 1 := by rw [abs_of_pos e_pos]; linarith only [e_bounds.2]
private lemma ds : |d| ≤ 1 := abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩

theorem w0_ctrl (j : Bool) : Ctrl2 j (fun _ v _ => w0 v) (10^3) := by
  have hc : |c⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr c_pos),← one_div,div_le_iff₀ c_pos]
    linarith only [c_bounds.1]
  have h := ((Ctrl2.const ds).add ((Ctrl2.const es).mul (gap j))).mul (Ctrl2.const hc)
  unfold w0
  simp only [div_eq_mul_inv]
  exact h.mono (by norm_num)

theorem g_ctrl (j : Bool) : Ctrl2 j (fun _ => g) (10^180) := by
  have hd := ((w_ctrl j).add (w0_ctrl j)).mono (show 10^32+10^3 ≤ (10:ℝ)^33 by norm_num)
  have hl (_ : Bool) v u (ht : tile j v u) : 1/4 ≤ w v u + w0 v :=
    by linarith only [w_pos v u,w0_lower ht.1.le]
  have hf := hd.inv (k:=4) (E:=10^70) (by norm_num) hl (by norm_num)
  have hp : |c*p/q| ≤ 1 := by rw [abs_of_nonneg factor.1]; linarith only [factor.2]
  have h := (Ctrl2.const es).sub (((Ctrl2.const hp).mul (Ctrl2.u.sub (gap j))).mul hf)
  unfold g
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mono (by norm_num)

theorem wall_ctrl (j : Bool) : Ctrl2 j (fun _ => wall j) (10^62) := by
  have h := (((Ctrl2.const (show |-e| ≤ 1 by rw [abs_neg]; exact es)).mul Ctrl2.u).add
    ((Ctrl2.const cs).mul (W_ctrl j))).add (Ctrl2.const ds)
  exact h.mono (by norm_num)

private lemma stretch_val (j : Bool) : Val j (fun b _ _ => stretch b 1) 2 := by
  have hc := Center75.stretch_close (Y:=1) (by norm_num)
  have he (b d : Bool) : |stretch b 1-stretch d 1| ≤ tiny := by
    cases b <;> cases d
    · simpa only [sub_self,abs_zero] using tiny_pos.le
    · rw [abs_sub_comm]; exact hc
    · exact hc
    · simpa only [sub_self,abs_zero] using tiny_pos.le
  refine ⟨by norm_num,fun b _ _ _ => ?_,fun b d x t y u _ _ => ?_⟩
  · rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (stretch_one b).1)]
    exact (stretch_one b).2
  · linarith only [he b d,tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]

private lemma denom (j : Bool) : Ctrl2 j (fun b _ _ => (stretch b 1)⁻¹) 10 :=
  Ctrl2.of_scalar (((stretch_val j).inv (k:=2) (by norm_num)
    (fun b _ _ _ => (stretch_one b).1)).mono (by norm_num))

theorem J_ctrl (j : Bool) : Ctrl2 j (Jlog j) G := by
  cases j
  · have h := ((gap false).mul (g_ctrl false)).mul (denom false)
    change Ctrl2 false (fun b v u => (v-u0)*g v u/stretch b 1) G
    simp only [div_eq_mul_inv]
    exact h.mono (le_trans (by norm_num) (G_ge 184 (by decide)))
  · exact (wall_ctrl true).mono (G_ge 62 (by decide))

end
end Peak75.Coords
