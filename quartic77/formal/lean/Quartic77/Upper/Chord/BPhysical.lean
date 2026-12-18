import Quartic77.Flow.CCPhysical
import Quartic77.Upper.Chord.BDenom
import Quartic77.Upper.Chord.BScalarBase

/-! # Extension of Flow.CCPhysical down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Physical
open Center77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (1/10^4042:ℝ) 6
local notation "D" => (2*Real.pi)
variable {j : Bool} {s r h : ℝ}

structure Valid (j : Bool) (s r : ℝ) : Prop where
  mem : r ∈ J
  inside : tile j (r*Real.sin s) (stretch true (offset j+r*Real.cos s))
  smooth : DifferentiableAt ℝ (Function.uncurry (A j true)) (s,r)
  positive : 0 < d2 (A j true) s r
  margin : 0 < Denom j true s r

theorem R_valid (j : Bool) (s : ℝ) (hh : h ∈ Scalar.strip) : Valid j s (R j true s h) :=
  ⟨Ioo_subset_Icc_self (R_mem hh), R_tile hh, (R_A_smooth hh).differentiableAt (by norm_num),
    lt_of_lt_of_le (by norm_num) (R_lower hh), R_denom_pos hh⟩

theorem Valid.clear (hr : Valid j s r) : clear (cart j s r) :=
  Geom.inside (b:=true) hr.inside

theorem deficit_eq (hc : clear (cart j s r)) :
    deficit (cart j s r) = A j true s r := stretch_deficit j _ _ hc

theorem energy (hr : Valid j s r) :
    Chart.energy (location j s r) = Chart.T + eps*Real.log eps - A j true s r := by
  have he := deficit_energy (cart j s r) (L_ne j s r)
  rw [deficit_eq hr.clear] at he
  unfold location
  linarith only [he]

theorem side (hr : Valid j s r) :
    (if j then 0 < (location j s r).2 else (location j s r).2 < 0) ∧
      0 < Chart.ellipse (location j s r) := by
  refine ⟨location_side j s r, ?_⟩
  change 0 < Chart.K (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2
  rw [location, Aux.to_from _ (L_ne j s r)]
  exact (Geom.unclip hr.inside).2.1

private theorem domain (hr : Valid j s r) :
    Chart.Q (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Chart.Kstar (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    0 < Aux.thetaDen (cart j s r).1 (cart j s r).2 :=
  ⟨(Geom.Zpos hr.inside).ne', (Geom.Lpos (b:=true) hr.inside).ne', thetaDen_pos hr.inside⟩

private theorem scale_theta (j : Bool) (s r u v : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 u (sgn j*v) =
      u*P j true (r*Real.sin s) (stretch true (offset j+r*Real.cos s)) +
      v*V j true (r*Real.sin s) (stretch true (offset j+r*Real.cos s)) := by
  have h := Cap77.theta_linear (cart j s r).1 (cart j s r).2 1 0 0 (sgn j) u v
  simp only [mul_zero, mul_one, add_zero, zero_add, mul_comm v (sgn j)] at h
  exact h

theorem radial_theta (j : Bool) (s r : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (radial j s r).1 (radial j s r).2 =
      p j true s r := by
  dsimp only [radial]
  rw [scale_theta]
  unfold p
  ring

theorem tangent_theta (j : Bool) (s r d : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (tangent j s r d).1 (tangent j s r d).2 =
      p j true s r*d + w j true s r := by
  dsimp only [tangent]
  rw [scale_theta]
  unfold p w
  ring

/-- The positive margin controls the sign of the transverse form. -/
theorem radial_form (hr : Valid j s r) :
    form (cart j s r) (radial j s r) =
      -Aux.thetaDen (cart j s r).1 (cart j s r).2 * Denom j true s r := by
  obtain ⟨hq,hk,ht⟩ := domain hr
  have hD : HasDerivAt (fun u => deficit (cart j s u)) (d2 (A j true) s r) r := by
    apply (d2_has hr.smooth).congr_of_eventuallyEq
    filter_upwards [clear_near (radial_D j s r).continuousAt hr.clear] with z hz
    exact deficit_eq hz
  rw [deficit_form (radial_D j s r) hD (L_ne j s r) hq hk ht.ne', radial_theta]
  rfl

theorem radial_neg (hr : Valid j s r) : form (cart j s r) (radial j s r) < 0 := by
  rw [radial_form hr]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (domain hr).2.2) hr.margin

theorem multiplier_side (hr : Valid j s r) :
    if j then 0 < speed j s r else speed j s r < 0 :=
  speed_side (lt_of_lt_of_le (by norm_num) hr.mem.1) (radial_neg hr)

private theorem slope_cancel (u z p w rho : ℝ) (hz : z ≠ 0) (hq : z+rho*p ≠ 0) :
    let d := (rho*((p*u-w*z)/(z+rho*p))-u)/z
    u+z*d+rho*(p*d+w) = 0 := by
  dsimp
  field_simp
  ring

theorem trajectory {g : ℝ → ℝ} (hg : g s ∈ Scalar.strip)
    (hd : HasDerivAt g (rho * H j true s (g s)) s) :
    HasDerivAt (fun t => location j t (R j true t (g t)))
      (speed j s (R j true s (g s)) • field (location j s (R j true s (g s)))) s := by
  let u := fun t => R j true t (g t)
  let d := (rho*H j true s (g s)-d1 (A j true) s (u s)) / d2 (A j true) s (u s)
  have hr : Valid j s (u s) := R_valid j s hg
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain hr
  have hh : HasDerivAt (fun t => deficit (cart j t (u t)))
      (d1 (A j true) s (u s) + d2 (A j true) s (u s)*d) s := by
    have hv := along hr.smooth (hasDerivAt_id' s) hu
    simp only [mul_one] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [clear_near (tangent_D j hu).continuousAt hr.clear] with z hz
    exact deficit_eq hz
  have hc : d1 (A j true) s (u s) + d2 (A j true) s (u s)*d +
      rho*(p j true s (u s)*d+w j true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hr.positive.ne' hr.margin.ne'
  have hn : form (cart j s (u s)) (tangent j s (u s) d) = 0 := by
    rw [deficit_form (tangent_D j hu) hh (L_ne j s (u s)) hq hk ht.ne', tangent_theta,
      hc, mul_zero]
  exact location_D hu (radial_neg hr) hn

/-! ## The first-return bands -/

def line (j : Bool) := lineFor j (R j true 0)
def radius (j : Bool) (h s : ℝ) := R j true s (Scalar.flow (H j) h s)
def path (j : Bool) (h s : ℝ) := location j s (radius j h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_valid (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 D) :
    Valid j s (radius j h s) := R_valid j s (Scalar.mem C hh (time_mem hs))

theorem mark_energy (hh : h ∈ Scalar.strip) :
    Chart.energy ((line j).mark h) = Chart.T + eps * Real.log eps - h := by
  rw [line, mark, energy (R_valid j 0 hh), A_R hh]

theorem mark_coordinates (j : Bool) (h : ℝ) :
    (line j).mark h = (xi * sectionZ j (R j true 0 h), sectionZ j (R j true 0 h)) := by
  simp only [line, lineFor, Line.mark, zero_add, Function.comp_apply]
  ext <;> dsimp <;> ring

theorem path_initial (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) :
    path j h 0 = (line j).mark h := by
  rw [path, radius, Scalar.initial C hh, line, mark]

theorem path_terminal (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) :
    path j h D = (line j).mark (Scalar.ret (H j) h) := by
  have he := R_period (j:=j) (b:=true) (s:=0) (Scalar.mem C hh Scalar.end_time)
  rw [zero_add] at he
  rw [path, radius, he, location_period, line, mark]
  rfl

theorem first_segment (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) :
    ∃ c : Segment field, c.path 0 = (line j).mark (if !j then Scalar.ret (H j) h else h) ∧
      c.path c.T = (line j).mark (if !j then h else Scalar.ret (H j) h) ∧
      c.path '' Ioo 0 c.T = path j h '' Ioo 0 D := by
  let l := fun s => speed j s (radius j h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (j:=j) (b:=true) hm hd).continuousAt
      (radial_neg (radius_valid C hh hs)).ne).continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, if j then 0 < l s else l s < 0 :=
    fun _ hs => multiplier_side (radius_valid C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path j h) (l s • field (path j h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  cases j
  · obtain ⟨c,h0,hD,he⟩ := segment_neg full_turn hc hp hd
    exact ⟨c,h0.trans (path_terminal C hh),hD.trans (path_initial C hh),he⟩
  · obtain ⟨c,h0,hD,he⟩ := segment_pos full_turn hc hp hd
    exact ⟨c,h0.trans (path_initial C hh),hD.trans (path_terminal C hh),he⟩

theorem line_regular (hh : h ∈ Scalar.strip) :
    ContDiffAt ℝ 1 (line j).param h ∧ deriv (line j).param h ≠ 0 := by
  have hs : ContDiffAt ℝ 1 (R j true 0) h :=
    (R_smooth (j:=j) (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  refine ⟨(sectionZ_smooth j).contDiffAt.comp h hs, ?_⟩
  have hz := (R_valid j 0 hh).positive
  have hd := (((sectionZ_smooth j).differentiable (by norm_num) _).hasDerivAt.comp h
    (R_h (j:=j) (b:=true) (s:=0) hh)).deriv
  change deriv (sectionZ j ∘ R j true 0) h ≠ 0
  rw [hd]
  exact mul_ne_zero (sectionZ_regular _ _) (inv_ne_zero hz.ne')

theorem line_injective (j : Bool) : InjOn (line j).param Scalar.strip := by
  intro x hx y hy he
  have hu : R j true 0 x = R j true 0 y := sectionZ_injective j he
  exact (A_R (j:=j) (b:=true) (s:=0) hx).symm.trans ((congrArg (A j true 0) hu).trans (A_R hy))

end
end Center77.Wider.Physical
