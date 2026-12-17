import Quartic75.Exterior.EPCtrl2
import Quartic75.Exterior.EPCoordsDer

/-! # Polynomial bounds in the peak coordinates -/
namespace Peak75.Coords
open Quartic75
noncomputable section
set_option autoImplicit false

theorem one_ctrl (j : Bool) : Ctrl2 j (fun _ _ _ => 1) 1 := Ctrl2.const (by norm_num)
theorem invq_ctrl (j : Bool) : Ctrl2 j (fun _ _ _ => q⁻¹) 1 := by
  apply Ctrl2.const
  rw [abs_of_pos (inv_pos.mpr q_pos),← one_div,div_le_one q_pos]
  linarith only [q_bounds.1]

theorem k_ctrl (j : Bool) : Ctrl2 j (fun _ v _ => k v) (10^4) := by
  have h : |a| ≤ 3 := by rw [abs_of_pos a_pos]; linarith only [a_bounds.2]
  have h' : |k0| ≤ 1 := abs_le.mpr ⟨by linarith only [k0_bounds.1],by linarith only [k0_bounds.2]⟩
  exact (((Ctrl2.const h).mul Ctrl2.v.sq).sub (Ctrl2.const h')).mono (by norm_num)

theorem Z_ctrl' (j : Bool) : Ctrl2 j (fun _ => Z) (10^5) := by
  have hx : |1-p/q| ≤ 1 := abs_le.mpr ⟨by linarith only [pq_bounds.1],pq_bounds.2.le⟩
  have h := ((one_ctrl j).sub (((one_ctrl j).add (k_ctrl j)).mul (invq_ctrl j))).sub
    ((Ctrl2.const hx).mul Ctrl2.u.sq)
  unfold Z
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mono (by norm_num)

theorem Z_ctrl (j : Bool) : Ctrl2 j (fun _ => Z) G :=
  (Z_ctrl' j).mono (G_ge 5 (by decide))

theorem wSq_ctrl (j : Bool) : Ctrl2 j (fun _ => wSq) (10^5) := by
  have hp : |p| ≤ 2 := by rw [abs_of_pos p_pos]; linarith only [p_bounds.2]
  have h := (((one_ctrl j).sub ((Ctrl2.const hp).mul Ctrl2.u.sq)).add (k_ctrl j)).mul (invq_ctrl j)
  unfold wSq
  simp only [div_eq_mul_inv]
  exact h.mono (by norm_num)

theorem w_val (j : Bool) : Val j (fun _ => w) (10^6) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro b x y ht
    rw [abs_of_pos (w_pos _ _)]
    exact (w_bounds ht).2.trans (by norm_num)
  · intro b b' x y u v hx hu
    have hh := (wSq_ctrl j).ctrl0.val.lip b b' x y u v hx hu
    have he : wSq x y - wSq u v = (w x y - w u v)*(w x y + w u v) := by
      rw [← w_sq hx,← w_sq hu]
      ring
    have hp : 1/10 ≤ w x y + w u v := by linarith only [(w_bounds hx).1,(w_bounds hu).1]
    change |wSq x y - wSq u v| ≤ _ at hh
    rw [he,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hp)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hp (abs_nonneg (w x y-w u v))]

end
end Peak75.Coords
