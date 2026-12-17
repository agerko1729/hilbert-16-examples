import Quartic75.Exterior.ARData
import Quartic75.Exterior.EAPhysicalPolar
import Quartic75.Exterior.EAPolar
import Quartic75.Exterior.EAScalarBase
import Quartic75.Exterior.EAFanNominal
import Quartic75.Exterior.EAShapeLog

/-! # The regular negative levels of an annular chart -/
namespace Annular75.Nominal
open Quartic75 Set Function
open Dyadic.ChordForm (height)
export Peak75.Nominal (Curve)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h s : ℝ}

structure Graph (j : Bool) (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  periodic : Periodic r (2*π)
  tile' : ∀ s, tile j (V s (r s)) (X j false s (r s))
  level : ∀ s, A j false s (r s) = h
  large : 57/10 < h

def graph (hh : h ∈ Scalar.strip j) : Graph j h where
  r s := R j false s h
  smooth s := (R_smooth (j:=j) (b:=false) (s:=s) hh).comp
    (f:=fun t => (t,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem hh).1
  periodic s := R_period hh
  tile' _ := R_tile hh
  level _ := A_R hh
  large := hh.1

namespace Graph
variable (G : Graph j h)

def v (s : ℝ) := V s (G.r s)
def y (s : ℝ) := Y s (G.r s)
def u (s : ℝ) := fan false (G.y s)
def x (s : ℝ) := xCoord j (G.v s) (G.u s)
def t (s : ℝ) := yCoord j (G.v s) (G.u s)
theorem tile_at (s : ℝ) : tile j (G.v s) (G.u s) := G.tile' s
theorem strip (s : ℝ) : G.v s ∈ Icc 0 M := tile_strip (G.tile_at s)

theorem v_smooth (s : ℝ) : ContDiffAt ℝ 1 G.v s :=
  contDiffAt_const.sub ((G.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 G.y s := (G.smooth s).mul Real.contDiff_sin.contDiffAt
theorem y_cont : Continuous G.y := continuous_iff_continuousAt.mpr (fun s => (G.y_smooth s).continuousAt)
theorem u_smooth (s : ℝ) : ContDiffAt ℝ 1 G.u s :=
  ((Fan.smooth false).of_le (by norm_num)).contDiffAt.comp s (G.y_smooth s)
theorem x_smooth (s : ℝ) : ContDiffAt ℝ 1 G.x s :=
  ((Physical.x_smooth (G.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (G.v t,G.u t)) s ((G.v_smooth s).prodMk (G.u_smooth s))
theorem t_smooth (s : ℝ) : ContDiffAt ℝ 1 G.t s :=
  ((Physical.y_smooth (G.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (G.v t,G.u t)) s ((G.v_smooth s).prodMk (G.u_smooth s))

def curve : Curve where
  x := G.x
  u s := Aux.U (G.x s) (G.t s)
  w s := Aux.W (G.x s) (G.t s)
  x_smooth := G.x_smooth
  u_smooth s := (contDiffAt_const.mul (G.x_smooth s)).sub (contDiffAt_const.mul (G.t_smooth s))
  w_smooth s := (contDiffAt_const.mul (G.x_smooth s)).add (contDiffAt_const.mul (G.t_smooth s))
  pos s := by
    change 0 < Chart.Q _ _ ∧ Chart.K _ _ < 0
    have ht := G.tile_at s
    change 0 < Chart.Q (point j _ _).1 (point j _ _).2 ∧ Chart.K (point j _ _).1 (point j _ _).2 < 0
    rw [Physical.Q_eq ht, Physical.K_eq ht, neg_lt_zero]
    exact ⟨(one_div_pos.mpr G_pos).trans_le (Coords.Z_lower ht),(one_div_pos.mpr G_pos).trans_le (Coords.k_lower ht)⟩

theorem qeq (s : ℝ) : G.curve.z s = Z j (G.v s) (G.u s) := Physical.Q_eq (G.tile_at s)
theorem keq (s : ℝ) : Aux.K (G.curve.u s) (G.curve.w s) = -k j (G.v s) (G.u s) :=
  Physical.K_eq (G.tile_at s)

theorem v_period (s : ℝ) : G.v (s+2*π) = G.v s := by simp only [v,V,G.periodic s,Real.cos_add_two_pi]
theorem y_period (s : ℝ) : G.y (s+2*π) = G.y s := by simp only [y,Y,G.periodic s,Real.sin_add_two_pi]
theorem x_period (s : ℝ) : G.x (s+2*π) = G.x s := by simp only [x,u,G.v_period,G.y_period]
theorem t_period (s : ℝ) : G.t (s+2*π) = G.t s := by simp only [t,u,G.v_period,G.y_period]

structure Part (inner : Bool) (s : ℝ) : Prop where
  level : height (G.curve.u s) (G.curve.w s) = -h
  edge : RingChord.Edge inner (G.curve.z s) (-Aux.K (G.curve.u s) (G.curve.w s))

theorem energy (hy : |G.y s| ≤ 1) :
    -Real.log (Z j (G.v s) (G.u s)) - Real.log (k j (G.v s) (G.u s)) / Chart.m = h := by
  have he : B j false (G.v s) (G.u s) + depth false (G.y s) = h := G.level s
  rwa [(Fan.middle hy).1,add_zero,Coords.B_nominal (G.tile_at s)] at he

theorem height_eq (hy : |G.y s| ≤ 1) : height (G.curve.u s) (G.curve.w s) = -h := by
  change Real.log (G.curve.z s) + Real.log (Aux.K _ _)/Chart.m = -h
  rw [G.qeq,G.keq,Real.log_neg_eq_log]
  linarith only [G.energy hy]

theorem narrow (hy : |G.y s| ≤ 1) (hv : cut ≤ G.v s) :
    k j (G.v s) (G.u s) < 1/10^30 ∧ w0 < G.v s := by
  have hw := G.strip s
  have hz := hv.trans (Coords.Z_strip (j:=j) (u:=G.u s) hw).1
  have hk : k j (G.v s) (G.u s) < 1/10^30 := by
    by_contra! hn
    linarith only [Shape.mid_band hz hn,G.energy hy,G.large]
  refine ⟨hk,?_⟩
  have he : (M-G.v s)*(1/100) ≤ k j (G.v s) (G.u s) := by
    rw [Coords.k_factored hw hv]
    have ht : M-G.v s ≤ (M-G.v s)*coeff j (G.v s) (G.u s) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hw.2) (Coords.coeff_bounds hw hv).1
    exact mul_le_mul ht (Coords.J_bounds hw).1 (by norm_num) ((sub_nonneg.mpr hw.2).trans ht)
  unfold M at he
  unfold w0
  linarith only [he,hk]

theorem outer (hy : |G.y s| ≤ 1) (hc : 0 ≤ Real.cos s) : G.Part false s := by
  have hu : G.v s ≤ w0 := sub_le_self _ (mul_nonneg (G.positive s).le hc)
  have hv : G.v s < cut := by
    by_contra! hn
    exact hu.not_gt (G.narrow hy hn).2
  refine ⟨G.height_eq hy,?_⟩
  rw [G.qeq,G.keq,neg_neg,Coords.Z_small hv.le]
  refine ⟨hv,?_⟩
  rw [Coords.k_eq (G.strip s),Coords.Z_small hv.le]
  have hs := mul_le_mul p_bounds.2.le hv.le (G.strip s).1 (by norm_num)
  have hq : 0 ≤ q-p := by linarith only [q_bounds.1,p_bounds.2]
  unfold cut at hs
  linarith only [p_sharp.1,hs,mul_nonneg hq (sq_nonneg (W j (G.v s) (G.u s)))]

theorem inner (hy : |G.y s| ≤ 1) (hc : Real.cos s ≤ 0) : G.Part true s := by
  have hu : w0 ≤ G.v s := by
    unfold v V
    linarith only [mul_nonpos_of_nonneg_of_nonpos (G.positive s).le hc]
  have hv := (show cut < w0 by norm_num [cut,w0]).trans_le hu
  refine ⟨G.height_eq hy,?_⟩
  rw [G.qeq,G.keq,neg_neg]
  exact ⟨hv.trans_le (Coords.Z_strip (G.strip s)).1, (G.narrow hy hv.le).1⟩

theorem huge (hc : Real.cos s = 0) : 1 < |G.y s| := by
  by_contra! hn
  exact (G.inner hn hc.le).edge.1.not_gt (G.outer hn hc.ge).edge.1

end Graph
end
end Annular75.Nominal

