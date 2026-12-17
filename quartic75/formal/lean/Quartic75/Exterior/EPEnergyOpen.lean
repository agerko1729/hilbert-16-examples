import Quartic75.Exterior.EPEnergyBase
import Quartic75.Exterior.EPConstants

/-! # Regularity for the exterior charts where the clips are inactive -/
namespace Peak75.Energy
noncomputable section
open Quartic75 Function Filter
open scoped Topology
set_option autoImplicit false
variable {j b : Bool} {v u : ℝ}

theorem continuous (j b : Bool) : Continuous (uncurry (B j b)) :=
  continuous_aux j b fun _ h => w0_pos h

theorem w_smooth (h : 1/1000 < wSq v u) : ContDiffAt ℝ 2 (uncurry w) (v,u) := by
  have hd : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => wSq x.1 x.2) (v,u) := by
    unfold wSq k
    fun_prop
  have hw : wSq v u ≠ 0 := by linarith only [h]
  apply (hd.sqrt hw).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with x hx
  change Real.sqrt (max (1/1000) (wSq x.1 x.2)) = Real.sqrt (wSq x.1 x.2)
  rw [max_eq_right hx.le]

theorem J_smooth (hv : vmin ≤ v) (hw : 1/1000 < wSq v u) :
    ContDiffAt ℝ 2 (uncurry (Jlog j b)) (v,u) := by
  have hd : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w x.1 x.2) (v,u) := w_smooth hw
  change ContDiffAt ℝ 2 (fun x : ℝ × ℝ => Jlog j b x.1 x.2) (v,u)
  cases j
  · have hn : w v u + w0 v ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (w0_pos hv))
    have h0 : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w0 x.1) (v,u) := by unfold w0; fun_prop
    simp only [Jlog,Bool.false_eq_true,if_false,g]
    fun_prop (disch := assumption)
  · simp only [Jlog,if_true,wall,point,W]
    fun_prop

theorem smooth_aux (hv : vmin < v) (hw : 1/1000 < wSq v u)
    (hz : 1/1000 < Z v u) (hk : 1/G^2 < K j b v u) (hl : 1/10^6 < Jlog j b v u) :
    ContDiffAt ℝ 2 (uncurry (B j b)) (v,u) := by
  have hD : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w x.1 x.2) (v,u) := w_smooth hw
  have hZ : ContDiffAt ℝ 2 (uncurry Z) (v,u) := by unfold uncurry Z k; fun_prop
  have hK : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => K j b x.1 x.2) (v,u) := by
    unfold K Aux.shift W k
    fun_prop
  have hJ := J_smooth (j:=j) (b:=b) hv.le hw
  have hz' : Z v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hz)
  have hk' : K j b v u ≠ 0 := ne_of_gt ((one_div_pos.mpr (pow_pos G_pos 2)).trans hk)
  have hj' : Jlog j b v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hl)
  have hh : ContDiffAt ℝ 2 (uncurry (raw j b)) (v,u) :=
    ((contDiffAt_const.sub (hZ.log hz')).sub (contDiffAt_const.mul (hK.log hk'))).sub
      (contDiffAt_const.mul (hJ.log hj'))
  exact hh.congr_of_eventuallyEq (unclip_aux hv hz hk hl hJ.continuousAt).symm

#print axioms smooth_aux
end
end Peak75.Energy
