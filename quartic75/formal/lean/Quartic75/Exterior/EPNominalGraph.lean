import Quartic75.Exterior.EPNominalArc
import Quartic75.Exterior.EPNominalRoots
import Quartic75.Exterior.EPPolarDeriv
import Quartic75.Exterior.EPEnergyDiff
import Quartic75.Exterior.EPCoordsDer

/-! # The two peak contours and their U turning points -/
namespace Peak75.Nominal
open Quartic75 Set
open Dyadic.ChordForm (height)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi

structure Graph (j : Bool) (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  closed : r (2*π) = r 0
  tile' : ∀ s, tile j (V s (r s)) (X j false s (r s))
  level : ∀ s, A j false s (r s) = h

namespace Graph
variable {j : Bool} {h s : ℝ} (D : Graph j h)

def v (s : ℝ) := V s (D.r s)
def y (s : ℝ) := Y s (D.r s)
def u (s : ℝ) := X j false s (D.r s)
def w (s : ℝ) := W j (D.v s) (D.u s)
def x (s : ℝ) := c*D.u s+e*D.w s
theorem tile_at (s : ℝ) : tile j (D.v s) (D.u s) := D.tile' s

theorem v_gt (s : ℝ) : u0 < D.v s :=
  (show u0 < vmin by linarith only [u0_bounds.2,vmin_bounds.1]).trans (D.tile_at s).1

theorem v_smooth (s : ℝ) : ContDiffAt ℝ 1 D.v s :=
  contDiffAt_const.add ((D.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 D.y s :=
  contDiffAt_const.add ((D.smooth s).mul Real.contDiff_sin.contDiffAt)
theorem y_cont : Continuous D.y := continuous_iff_continuousAt.mpr (fun s => (D.y_smooth s).continuousAt)
theorem u_smooth (s : ℝ) : ContDiffAt ℝ 1 D.u s :=
  ((Polar.U_smooth j false).of_le (by norm_num)).contDiffAt.comp
    (f:=fun t => (D.v t,D.y t)) s ((D.v_smooth s).prodMk (D.y_smooth s))
theorem w_smooth (s : ℝ) : ContDiffAt ℝ 1 D.w s :=
  ((Coords.W_smooth (D.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (D.v t,D.u t)) s ((D.v_smooth s).prodMk (D.u_smooth s))

theorem qeq (s : ℝ) : Aux.Q (D.u s) (D.w s) = Z (D.v s) (D.u s) := Coords.Qid (D.tile_at s)
theorem keq (s : ℝ) : Aux.K (D.u s) (D.w s) = -k (D.v s) := Coords.Kid (D.tile_at s)
theorem pos (s : ℝ) : 0 < Aux.Q (D.u s) (D.w s) ∧ Aux.K (D.u s) (D.w s) < 0 := by
  rw [D.qeq,D.keq,neg_lt_zero]
  exact ⟨lt_of_lt_of_le (by norm_num) (Coords.Z_lower (D.tile_at s)),
    (one_div_pos.mpr G_pos).trans_le (D.tile_at s).2.1⟩

def curve : Curve where
  x := D.x
  u := D.u
  w := D.w
  x_smooth s := (contDiffAt_const.mul (D.u_smooth s)).add (contDiffAt_const.mul (D.w_smooth s))
  u_smooth := D.u_smooth
  w_smooth := D.w_smooth
  pos := D.pos

theorem energy (s : ℝ) :
    height (D.u s) (D.w s) = F0-h+depth j false (D.y s) := by
  have he : B j false (D.v s) (D.u s) + depth j false (D.y s) = h := D.level s
  have hb : Energy.raw j false (D.v s) (D.u s) = B j false (D.v s) (D.u s) :=
    (Energy.unclip (b:=false) (D.tile_at s)).self_of_nhds
  rw [← hb,Energy.raw,K,show ep false=0 from rfl,zero_mul,sub_zero,zero_mul,sub_zero] at he
  rw [height,D.qeq,D.keq,Real.log_neg_eq_log,div_eq_mul_inv]
  linarith only [he]

theorem end_eq : D.u (2*π) = D.u 0 ∧ D.w (2*π) = D.w 0 := by
  have hv : D.v (2*π) = D.v 0 := by simp only [v,V,D.closed,Real.cos_two_pi,Real.cos_zero]
  have hy : D.y (2*π) = D.y 0 := by simp only [y,Y,D.closed,Real.sin_two_pi,Real.sin_zero]
  have hu : D.u (2*π) = D.u 0 := by
    change U j false (D.v _) (D.y _) = U j false (D.v _) (D.y _)
    rw [hv,hy]
  exact ⟨hu,by rw [w,w,hv,hu]⟩

theorem y_one (hs : Real.sin s = 0) : D.y s = 1 := by rw [y,Y,hs,mul_zero,add_zero]
theorem u_zero (hs : Real.sin s = 0) : D.u s = 0 := by
  change U j false (D.v s) (D.y s) = _
  rw [D.y_one hs]
  cases j <;> norm_num [U,z,stretch_nominal]

theorem height_eq (hs : j = true ∨ 0 ≤ D.y s) : height (D.u s) (D.w s) = F0-h := by
  rw [D.energy]
  cases j
  · have hy : 0 ≤ D.y s := hs.resolve_left Bool.false_ne_true
    simp only [depth,Bool.false_eq_true,if_false,stretch_nominal,max_eq_left hy,
      show ep false = 0 from rfl,zero_mul,add_zero,sub_self]
  · simp only [depth,if_true,add_zero]

theorem wsign (s : ℝ) : sgn j * |D.w s| = D.w s := by
  rw [w,Coords.W_abs]
  rfl

private theorem turn (hs : Real.sin s = 0) :
    q*(1-D.curve.z s)-1 = kAt (F0-h) (D.curve.z s) := by
  have he := D.height_eq (s:=s) (Or.inr (by rw [D.y_one hs]; norm_num))
  change q*(1-Aux.Q (D.u s) (D.w s))-1 = kAt (F0-h) (Aux.Q (D.u s) (D.w s))
  rw [kAt_eq (D.pos s).2 he,D.u_zero hs,Aux.K,Aux.Q,q]
  ring

theorem turns : Turns (F0-h) (D.curve.z 0) (D.curve.z π) := by
  refine ⟨(D.pos 0).1,?_,D.turn Real.sin_zero,D.turn Real.sin_pi⟩
  change Aux.Q (D.u 0) (D.w 0) < Aux.Q (D.u π) (D.w π)
  rw [D.qeq,D.qeq,D.u_zero Real.sin_zero,D.u_zero Real.sin_pi,Z,Z]
  have hv : D.v π < D.v 0 := by
    rw [v,v,V,V,Real.cos_pi,Real.cos_zero]
    linarith only [D.positive 0,D.positive π]
  have hv' : 0 < D.v π := by linarith only [(D.tile_at π).1,vmin_bounds.1]
  have hk : k (D.v π) < k (D.v 0) := sub_lt_sub_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hv'.le (by decide : (2:ℕ) ≠ 0)) Coords.a_pos) _
  exact sub_lt_sub_right (sub_lt_sub_left
    (div_lt_div_of_pos_right (add_lt_add_right hk 1) Coords.q_pos) 1) _

theorem first_y (hs : s ∈ Icc 0 π) : 1 ≤ D.y s :=
  le_add_of_nonneg_right (mul_nonneg (D.positive s).le (Real.sin_nonneg_of_mem_Icc hs))
theorem last_y (hs : s ∈ Icc π (2*π)) : D.y s ≤ 1 := by
  have he : Real.sin s = -Real.sin (s-π) := by rw [← Real.sin_add_pi,sub_add_cancel]
  have ht : s-π ∈ Icc 0 π := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hn : Real.sin s ≤ 0 := by rw [he]; exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ht)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (D.positive s).le hn)

end Graph
end
end Peak75.Nominal

