import Quartic75.Center.CCPhysicalPolar
import Quartic75.Center.CCForm
import Quartic75.Center.CCScalarBase
import Quartic75.Center.CCDenom

/-!
# Physical return bands on the two sides of the central cut

The radial margin has the same sign on both sides. The chart
determinant changes sign, so increasing angle follows the field
above the cut and gives a backward return below it.
-/

namespace Center75.Physical
open Quartic75 Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (1/100:ℝ) 6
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
  have h := Cap75.theta_linear (cart j s r).1 (cart j s r).2 1 0 0 (sgn j) u v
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

def band (C : Scalar.Bounds (H j)) : Band field Scalar.launch (Scalar.ret (H j)) where
  line := line j
  backward := !j
  segment := fun _ hh => (first_segment C hh).choose
  initial := fun _ hh => (first_segment C hh).choose_spec.1
  terminal := fun _ hh => (first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨q,hq,he⟩
    have hmem : (line j).mark q ∈ path j h '' Ioo 0 D :=
      (first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,hs'⟩ := hmem
    have hr := (radius_valid C hh (Ioo_subset_Icc_self hs)).mem
    have hz := R_mem (j:=j) (b:=true) (s:=0) (Scalar.launch_subset hq)
    rw [line, mark, path] at hs'
    exact avoids hs (lt_of_lt_of_le (by norm_num) hr.1) (lt_trans (by norm_num) hz.1) hs'
  isOpen := isOpen_Ioo
  injective := (line_injective j).mono Scalar.launch_subset
  regular := fun _ hh => (line_regular (Scalar.launch_subset hh)).1.contDiffWithinAt
  transverse := by
    intro h hh
    have hs := Scalar.launch_subset hh
    refine ⟨(line_regular hs).2, ?_⟩
    rw [line, mark]
    exact transverse (radial_neg (R_valid j 0 hs))

theorem band_point (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path j h s := by
  have h0 : (0:ℝ) ∈ Icc 0 D := ⟨le_rfl,full_turn.le⟩
  have hD : D ∈ Icc 0 D := ⟨full_turn.le,le_rfl⟩
  rcases ht.1.eq_or_lt with rfl | ht₀
  · have he := (first_segment C hh).choose_spec.1
    cases j
    · exact ⟨D,hD,he.trans (path_terminal C hh).symm⟩
    · exact ⟨0,h0,he.trans (path_initial C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    have hf := (first_segment C hh).choose_spec.2.1
    cases j
    · exact ⟨0,h0,hf.trans (path_initial C hh).symm⟩
    · exact ⟨D,hD,hf.trans (path_terminal C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path j h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    (if j then 0 < (((band C).segment h hh).path t).2 else (((band C).segment h hh).path t).2 < 0) ∧
      0 < Chart.ellipse (((band C).segment h hh).path t) := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side (radius_valid C hh hs)

/-- The same energy label works for both orientations. -/
theorem band_energy (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy ((line j).mark h)| ≤ tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he, path, energy (radius_valid C hh hs), radius, A_R hm, mark_energy (Scalar.launch_subset hh),
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact Scalar.drift C hh (time_mem hs)

theorem band_tile (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ X u, tile j X u ∧ 0 < u ∧
      Aux.toPlane (((band C).segment h hh).path t) = point j X u := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he, path, location, Aux.to_from _ (L_ne j s (radius j h s))]
  exact ⟨_,_, (radius_valid C hh hs).inside, stretch_pos _, rfl⟩

private theorem eps_upper : eps ≤ 1/10^16 := by
  have h := pow_le_pow_of_le_one tiny_pos.le
    (tiny_small.trans (by norm_num : (1/100:ℝ) ≤ 1)) (by decide : 1 ≤ 10)
  rw [pow_one] at h
  exact (eps_small.le.trans h).trans (tiny_le 16 (by decide))

private theorem eps_log_lower : -(5*10^8) ≤ Real.log eps := by
  rw [eps_power, Real.log_pow]
  have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
  norm_num at he ⊢
  linarith only [he]

/-- In particular the wide family lies below both earlier families. -/
theorem energy_range {E : ℝ} (hh : h ∈ Scalar.launch)
    (he : |E - (Chart.T + eps*Real.log eps - h)| ≤ tiny) :
    E ∈ Ioo (Chart.T-52) (Chart.T-1/1000) := by
  have hu := Real.log_nonpos eps_pos.le (eps_upper.trans (by norm_num))
  have hp := mul_nonpos_of_nonneg_of_nonpos eps_pos.le hu
  have hl := mul_le_mul_of_nonneg_left eps_log_lower eps_pos.le
  rw [abs_le] at he
  constructor <;> linarith only [he.1, he.2, hh.1, hh.2, hp, hl, eps_upper, tiny_le 3 (by decide)]

theorem band_height (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    Chart.energy (((band C).segment h hh).path t) ∈ Ioo (Chart.T-52) (Chart.T-1/1000) := by
  have he := band_energy C hh ht
  rw [mark_energy (Scalar.launch_subset hh)] at he
  exact energy_range hh he

theorem trace_disjoint {k : Bool} {g : ℝ} (C : Scalar.Bounds (H j)) (E : Scalar.Bounds (H k))
    (hh : h ∈ Scalar.launch) (hg : g ∈ Scalar.launch) (hs : j ≠ k ∨ 2*tiny < |h-g|) :
    Disjoint ((band C).segment h hh).trace ((band E).segment g hg).trace := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t,ht,he⟩ ⟨u,hu,hf⟩
  have ht' := Ico_subset_Icc_self ht
  have hu' := Ico_subset_Icc_self hu
  rcases hs with hs|hs
  · have h₁ := (band_side C hh ht').1
    have h₂ := (band_side E hg hu').1
    rw [he] at h₁
    rw [hf] at h₂
    cases j <;> cases k <;> simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂
    · exact hs rfl
    · exact (not_lt_of_ge h₂.le) h₁
    · exact (not_lt_of_ge h₁.le) h₂
    · exact hs rfl
  · have h₁ := band_energy C hh ht'
    have h₂ := band_energy E hg hu'
    rw [he, mark_energy (Scalar.launch_subset hh), abs_le] at h₁
    rw [hf, mark_energy (Scalar.launch_subset hg), abs_le] at h₂
    apply (not_le_of_gt hs)
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- At the opposite crossing the nominal radius is the offset
plus the cube root of the height. Even after the comparison error
the angular ordinate is at most -0.01. -/
theorem opposite_radius (j : Bool) (hh : h ∈ Scalar.strip) :
    1/100 ≤ R j true Real.pi h - offset j := by
  have hf : Continuous (fun z : ℝ => z^3) := by fun_prop
  have hm : h ∈ Icc ((1/10:ℝ)^3) (4^3) := by
    constructor <;> linarith only [hh.1, hh.2]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (1/10:ℝ) ≤ 4) hf.continuousOn hm
  have ho : 0 ≤ offset j ∧ offset j ≤ 1 := by cases j <;> norm_num [offset]
  have hr : offset j + z ∈ J := by constructor <;> linarith only [hz.1, hz.2, ho.1, ho.2]
  have hy : offset j + (offset j + z) * Real.cos Real.pi = -z := by rw [Real.cos_pi]; ring
  have ht : stretch false (-z) = 0 := by
    rw [stretch_nominal, max_eq_right (by linarith only [hz.1])]
    norm_num
  have ha : A j false Real.pi (offset j + z) = h := by
    simp only [A, Real.sin_pi, mul_zero, hy, ht, Energy.B0, show et false = 0 from rfl,
      zero_mul, add_zero]
    linarith only [he]
  have hd := R_close (j:=j) (s:=Real.pi) hh hh (by simpa only [sub_self, abs_zero] using tiny_pos.le)
  rw [R_unique hh hr ha] at hd
  have hc : G^20*tiny ≤ 1/1000 := by
    have hv := suppressed (m:=20) (n:=1) (by decide)
    rw [pow_one] at hv
    exact hv.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [G_ge 3 (by decide)]))
  linarith only [(abs_le.mp (hd.trans hc)).1, hz.1]

private theorem opposite_stretch (hr : 1/100 ≤ r) : stretch true (-r) < eps^2 := by
  have hrr : (1/100:ℝ)^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hr _
  have hrp : 0 ≤ r := le_trans (by norm_num) hr
  have hv := stretch_eq (-r)
  rw [eta] at hv
  have ht := stretch_pos (-r)
  have he : stretch true (-r) / eps < eps := by
    by_contra! hn
    have hk := mul_le_mul_of_nonneg_left (eps_log_lower.trans (Real.log_le_log eps_pos hn)) eps_pos.le
    linarith only [hk, eps_upper, hrr, hv, ht, mul_nonneg eps_pos.le hrp]
  simpa only [pow_two] using (div_lt_iff₀ eps_pos).mp he

/-- Each segment passes exponentially close to the projective cut. -/
theorem band_near_cut (C : Scalar.Bounds (H j)) (hh : h ∈ Scalar.launch) :
    ∃ t ∈ Ioo 0 ((band C).segment h hh).T,
      |Chart.L (((band C).segment h hh).path t)| < eps^2 := by
  have hs : Real.pi ∈ Ioo 0 D := ⟨Real.pi_pos, by linarith only [Real.pi_pos]⟩
  have hm : path j h Real.pi ∈ ((band C).segment h hh).path '' Ioo 0 ((band C).segment h hh).T :=
    (first_segment C hh).choose_spec.2.2.symm ▸ ⟨Real.pi, hs, rfl⟩
  obtain ⟨t,ht,he⟩ := hm
  refine ⟨t,ht,?_⟩
  rw [he, path, location, Chart.L, Aux.fromPlane, one_div_one_div, cart,
    L_abs _ _ _ (stretch_pos _).le, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, ← neg_sub]
  exact opposite_stretch (opposite_radius j (Scalar.mem C hh (time_mem (Ioo_subset_Icc_self hs))))

#print axioms band
#print axioms band_side
#print axioms band_energy
#print axioms band_height
#print axioms trace_disjoint
#print axioms band_near_cut

end
end Center75.Physical
