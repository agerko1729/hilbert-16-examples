import Quartic75.Exterior.EAEnergyBase
import Quartic75.Exterior.EACoords

/-! # Local deficit on the two annular charts -/
namespace Annular75.Energy
open Quartic75 Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {w u : ℝ} {j b : Bool}

theorem continuous (j b : Bool) : Continuous (uncurry (B j b)) :=
  continuous_aux j b (fun u => lt_of_lt_of_le (by norm_num) (Coords.a_bounds j u).1)

theorem args_smooth (h : tile j w u) :
    ContDiffAt ℝ 2 (uncurry (Z j)) (w,u) ∧ ContDiffAt ℝ 2 (uncurry (K j b)) (w,u) ∧
      ContDiffAt ℝ 2 (uncurry (Jlog j)) (w,u) :=
  smooth_aux (lt_of_lt_of_le (by norm_num) (Coords.a_bounds j u).1)
    (lt_of_lt_of_le (by norm_num) (Coords.root_lower j u))
    (lt_of_lt_of_le (by norm_num) (Coords.D_bounds (tile_strip h)).1)

theorem unclip (h : tile j w u) : uncurry (raw j b) =ᶠ[𝓝 (w,u)] uncurry (B j b) := by
  obtain ⟨hz,hk,hj⟩ := Coords.inside (b:=b) h
  obtain ⟨sz,sk,sj⟩ := args_smooth (b:=b) h
  exact unclip_aux (tile_open h) hz hk hj sz.continuousAt sk.continuousAt sj.continuousAt

theorem smooth (h : tile j w u) : ContDiffAt ℝ 2 (uncurry (B j b)) (w,u) := by
  obtain ⟨hz,hk,hj⟩ := Coords.inside (b:=b) h
  obtain ⟨sz,sk,sj⟩ := args_smooth (b:=b) h
  have hg : 0 < 1/G^2 := one_div_pos.mpr (pow_pos G_pos 2)
  have hs : ContDiffAt ℝ 2 (uncurry (raw j b)) (w,u) :=
    ((sz.log (hg.trans hz).ne').neg.sub (contDiffAt_const.mul (sk.log (hg.trans hk).ne'))).sub
      (contDiffAt_const.mul (sj.log (lt_trans (by norm_num) hj).ne'))
  exact hs.congr_of_eventuallyEq (unclip h).symm

theorem B_near (h : tile j w u) :
    uncurry (B j false) =ᶠ[𝓝 (w,u)] fun v => - Real.log (Z j v.1 v.2) - Real.log (k j v.1 v.2)/Chart.m := by
  filter_upwards [unclip (b:=false) h] with y hy
  rw [← hy]
  simp only [uncurry,raw,K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]
  ring

#print axioms smooth
end
end Annular75.Energy
