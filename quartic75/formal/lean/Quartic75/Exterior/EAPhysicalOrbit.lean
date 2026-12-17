import Quartic75.Exterior.EAPhysicalSection
import Quartic75.Exterior.EAScalarBase
import Quartic75.Exterior.EADenom

/-! # Trajectories of the angular scalar equation follow the physical field -/
namespace Annular75.Physical
open Quartic75 Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r h : ℝ}

structure Valid (j : Bool) (s r : ℝ) : Prop where
  positive : 0 < r
  inside : On j s r
  near : ∀ᶠ z in 𝓝 (s,r), On j z.1 z.2
  smooth : DifferentiableAt ℝ (Function.uncurry (A j true)) (s,r)
  growth : 0 < d2 (A j true) s r
  margin : 0 < Denom j true s r

theorem R_valid (s : ℝ) (hh : h ∈ Scalar.strip j) :
    Valid j s (R j true s h) := by
  let r := R j true s h
  have hr := R_mem (b:=true) (s:=s) hh
  have he : A j true s r < hi j := (A_R hh).trans_lt hh.2
  have hc := (R_A_smooth (b:=true) (s:=s) hh).differentiableAt (by norm_num)
  refine ⟨lt_trans (by norm_num) hr.1, R_tile hh, ?_, hc,
    lt_of_lt_of_le (by norm_num) (R_lower hh), R_denom_pos hh⟩
  have hv : ∀ᶠ z in 𝓝 (s,r), z.2 ∈ Ioo (1/10^6:ℝ) 6 :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hr)
  filter_upwards [hv,hc.continuousAt.eventually (gt_mem_nhds he)] with z hz ha
  exact shape_est.A_tile (Ioo_subset_Icc_self hz) ha.le

private theorem domain (ht : On j s r) :
    Chart.Q (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Chart.Kstar (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Aux.thetaDen (cart j s r).1 (cart j s r).2 < 0 := by
  rw [cart,Q_eq ht,Kstar_eq ht]
  have hp := Coords.inside (b:=true) ht
  exact ⟨((one_div_pos.mpr (pow_pos G_pos 2)).trans hp.1).ne',
    neg_ne_zero.mpr ((one_div_pos.mpr (pow_pos G_pos 2)).trans hp.2.1).ne',thetaDen_neg ht⟩

theorem radial_form (hr : Valid j s r) :
    form (cart j s r) (radial j s r) =
      -Aux.thetaDen (cart j s r).1 (cart j s r).2 * Denom j true s r := by
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hD : HasDerivAt (fun u => deficit j (cart j s u)) (d2 (A j true) s r) r := by
    apply (d2_has hr.smooth).congr_of_eventuallyEq
    have h : ContinuousAt (fun u => (s,u)) r := continuousAt_const.prodMk continuousAt_id
    exact (h.eventually hr.near).mono (fun _ hz => deficit_eq hz)
  rw [deficit_form (radial_D hr.inside) hD (L_ne hr.inside) hq hk ht.ne,radial_theta]
  rfl

theorem radial_pos (hr : Valid j s r) : 0 < form (cart j s r) (radial j s r) := by
  rw [radial_form hr]
  exact mul_pos (neg_pos.mpr (domain hr.inside).2.2) hr.margin

theorem multiplier_pos (hr : Valid j s r) : 0 < speed j s r :=
  speed_pos hr.inside hr.positive (radial_pos hr)

private theorem slope_cancel (u z p w rho : ℝ) (hz : z ≠ 0) (hq : z+rho*p ≠ 0) :
    let d := (rho*((p*u-w*z)/(z+rho*p))-u)/z
    u+z*d+rho*(p*d+w) = 0 := by
  dsimp
  field_simp
  ring

theorem trajectory {g : ℝ → ℝ} (hg : g s ∈ Scalar.strip j)
    (hd : HasDerivAt g (sigma * H j true s (g s)) s) :
    HasDerivAt (fun t => location j t (R j true t (g t)))
      (speed j s (R j true s (g s)) • field (location j s (R j true s (g s)))) s := by
  let u := fun t => R j true t (g t)
  let d := (sigma*H j true s (g s)-d1 (A j true) s (u s)) / d2 (A j true) s (u s)
  have hr : Valid j s (u s) := R_valid s hg
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hh : HasDerivAt (fun t => deficit j (cart j t (u t)))
      (d1 (A j true) s (u s) + d2 (A j true) s (u s)*d) s := by
    have hv := along hr.smooth (hasDerivAt_id' s) hu
    simp only [mul_one] at hv
    apply hv.congr_of_eventuallyEq
    exact ((continuousAt_id.prodMk hu.continuousAt).eventually hr.near).mono
      (fun _ hz => deficit_eq hz)
  have hc : d1 (A j true) s (u s) + d2 (A j true) s (u s)*d +
      sigma*(rad j true s (u s)*d+ang j true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hr.growth.ne' hr.margin.ne'
  have hz : form (cart j s (u s)) (tangent j s (u s) d) = 0 := by
    rw [deficit_form (tangent_D hr.inside hu) hh (L_ne hr.inside) hq hk ht.ne, tangent_theta,
      hc,mul_zero]
  exact location_D hr.inside hu (radial_pos hr) hz

#print axioms trajectory
end
end Annular75.Physical
