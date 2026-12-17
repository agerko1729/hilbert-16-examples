import Quartic75.Medium.UNPhysicalPolar
import Quartic75.Medium.UNForm
import Quartic75.Medium.LNScalarBase
import Quartic75.Medium.UNDenom

/-!
# The upper first returns in physical time

Increasing s gives positive physical time on the upper side.
Only the radii at the prescribed heights need satisfy the radial
margin. The logarithmic clips are strictly inactive there.
-/

namespace Mid75.Upper.Physical
open Quartic75 Dynamics Set Filter Mid75.Physical
open scoped Topology
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (1/100:ℝ) 6
local notation "D" => (2*Real.pi)
variable {s r h : ℝ}

structure Valid (s r : ℝ) : Prop where
  mem : r ∈ J
  inside : tile (r*Real.sin s) (stretch true (63/100+r*Real.cos s))
  smooth : DifferentiableAt ℝ (Function.uncurry (A true)) (s,r)
  positive : 0 < d2 (A true) s r
  margin : 0 < Denom true s r

theorem R_valid (s : ℝ) (hh : h ∈ Scalar.strip) : Valid s (R true s h) :=
  ⟨Ioo_subset_Icc_self (R_mem hh), R_tile hh, (R_A_smooth hh).differentiableAt (by norm_num),
    lt_of_lt_of_le (by norm_num) (R_lower hh), R_denom_pos hh⟩

theorem Valid.clear (hr : Valid s r) : clear (cart s r) :=
  Geom.inside (b:=true) hr.inside

theorem deficit_eq (hc : clear (cart s r)) :
    deficit (cart s r) = correction + A true s r := stretch_deficit _ _ hc

theorem energy (hr : Valid s r) :
    Chart.energy (location s r) = Chart.T + eps*Real.log eta - a^2*A true s r := by
  have he := deficit_energy (cart s r) (L_pos s r).ne'
  rw [deficit_eq hr.clear, eq_div_iff (pow_ne_zero _ a_pos.ne'), correction,
    add_mul, div_mul_cancel₀ _ (pow_ne_zero _ a_pos.ne')] at he
  unfold Chart.energy location
  linarith only [he]

theorem side (hr : Valid s r) :
    0 < (location s r).2 ∧ 0 < Chart.ellipse (location s r) := by
  refine ⟨one_div_pos.mpr (L_pos s r), ?_⟩
  change 0 < Chart.K (Aux.toPlane (location s r)).1 (Aux.toPlane (location s r)).2
  rw [location, Aux.to_from _ (L_pos s r).ne']
  exact (Geom.unclip hr.inside).2.1

private theorem domain (hr : Valid s r) :
    Chart.Q (cart s r).1 (cart s r).2 ≠ 0 ∧
    Chart.Kstar (cart s r).1 (cart s r).2 ≠ 0 ∧
    0 < Aux.thetaDen (cart s r).1 (cart s r).2 :=
  ⟨(Geom.Zpos hr.inside).ne', (Geom.Lpos (b:=true) hr.inside).ne', thetaDen_pos hr.inside⟩

private theorem scale_theta (s r u v : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 u v =
      u*P true (r*Real.sin s) (stretch true (63/100+r*Real.cos s)) +
      v*V true (r*Real.sin s) (stretch true (63/100+r*Real.cos s)) := by
  have h := theta_linear (cart s r).1 (cart s r).2 1 0 0 1 u v
  simp only [mul_zero, mul_one, add_zero, zero_add] at h
  exact h

theorem radial_theta (s r : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 (radial s r).1 (radial s r).2 = p true s r := by
  dsimp only [radial]
  rw [scale_theta]
  unfold p
  ring

theorem tangent_theta (s r d : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 (tangent s r d).1 (tangent s r d).2 =
      p true s r*d + w true s r := by
  dsimp only [tangent]
  rw [scale_theta]
  unfold p w
  ring

/-- The denominator margin controls the sign of physical time. -/
theorem radial_form (hr : Valid s r) :
    form (cart s r) (radial s r) =
      -a^2 * Aux.thetaDen (cart s r).1 (cart s r).2 * Denom true s r := by
  obtain ⟨hq,hk,ht⟩ := domain hr
  have hD : HasDerivAt (fun u => deficit (cart s u)) (d2 (A true) s r) r := by
    apply ((d2_has hr.smooth).const_add correction).congr_of_eventuallyEq
    filter_upwards [clear_near (radial_D s r).continuousAt hr.clear] with z hz
    exact deficit_eq hz
  rw [deficit_form (radial_D s r) hD (L_pos s r).ne' hq hk ht.ne', radial_theta]
  rfl

theorem radial_neg (hr : Valid s r) : form (cart s r) (radial s r) < 0 := by
  rw [radial_form hr]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos a_pos)) (domain hr).2.2) hr.margin

theorem multiplier_pos (hr : Valid s r) : 0 < speed s r :=
  speed_pos (lt_of_lt_of_le (by norm_num) hr.mem.1) (radial_neg hr)

private theorem slope_cancel (u z p w rho : ℝ) (hz : z ≠ 0) (hq : z+rho*p ≠ 0) :
    let d := (rho*((p*u-w*z)/(z+rho*p))-u)/z
    u+z*d+rho*(p*d+w) = 0 := by
  dsimp
  field_simp
  ring

theorem trajectory {g : ℝ → ℝ} (hg : g s ∈ Scalar.strip)
    (hd : HasDerivAt g (rho * H true s (g s)) s) :
    HasDerivAt (fun t => location t (R true t (g t)))
      (speed s (R true s (g s)) • field (location s (R true s (g s)))) s := by
  let u := fun t => R true t (g t)
  let d := (rho*H true s (g s)-d1 (A true) s (u s)) / d2 (A true) s (u s)
  have hr : Valid s (u s) := R_valid s hg
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain hr
  have hh : HasDerivAt (fun t => deficit (cart t (u t)))
      (d1 (A true) s (u s) + d2 (A true) s (u s)*d) s := by
    have hv := (along hr.smooth (hasDerivAt_id' s) hu).const_add correction
    simp only [mul_one] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [clear_near (tangent_D hu).continuousAt hr.clear] with z hz
    exact deficit_eq hz
  have hc : d1 (A true) s (u s) + d2 (A true) s (u s)*d +
      rho*(p true s (u s)*d+w true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hr.positive.ne' hr.margin.ne'
  have hn : form (cart s (u s)) (tangent s (u s) d) = 0 := by
    rw [deficit_form (tangent_D hu) hh (L_pos s (u s)).ne' hq hk ht.ne', tangent_theta,
      hc, mul_zero]
  exact location_D hu (radial_neg hr) hn

/-! ## The first-return band -/

def line := lineFor (R true 0)
def radius (h s : ℝ) := R true s (Scalar.flow H h s)
def path (h s : ℝ) := location s (radius h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_mem (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 D) :
    radius h s ∈ J :=
  Ioo_subset_Icc_self (R_mem (Scalar.mem C hh (time_mem hs)))

theorem radius_valid (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 D) :
    Valid s (radius h s) := R_valid s (Scalar.mem C hh (time_mem hs))

theorem mark_energy (hh : h ∈ Scalar.strip) :
    Chart.energy (line.mark h) = Chart.T + eps * Real.log eta - a^2*h := by
  rw [line, mark, energy (R_valid 0 hh), A_R hh]

theorem mark_coordinates (h : ℝ) :
    line.mark h = (xi * sectionZ (R true 0 h), sectionZ (R true 0 h)) := by
  simp only [line, lineFor, Line.mark, zero_add, Function.comp_apply]
  ext <;> dsimp <;> ring

theorem path_initial (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) :
    path h 0 = line.mark h := by
  rw [path, radius, Scalar.initial C hh, line, mark]

theorem path_terminal (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) :
    path h D = line.mark (Scalar.ret H h) := by
  have he := R_period (b:=true) (s:=0) (Scalar.mem C hh Scalar.end_time)
  rw [zero_add] at he
  rw [path, radius, he, location_period, line, mark]
  rfl

theorem first_segment (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) :
    ∃ c : Segment field, c.path 0 = line.mark h ∧
      c.path c.T = line.mark (Scalar.ret H h) ∧ c.path '' Ioo 0 c.T = path h '' Ioo 0 D := by
  let l := fun s => speed s (radius h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (b:=true) hm hd).continuousAt
      (radial_neg (radius_valid C hh hs)).ne).continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, 0 < l s := fun _ hs => multiplier_pos (radius_valid C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path h) (l s • field (path h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  simpa only [path_initial C hh, path_terminal C hh] using segment_pos full_turn hc hp hd

theorem line_regular (hh : h ∈ Scalar.strip) :
    ContDiffAt ℝ 1 line.param h ∧ deriv line.param h < 0 := by
  have hs : ContDiffAt ℝ 1 (R true 0) h :=
    (R_smooth (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  refine ⟨sectionZ_smooth.contDiffAt.comp h hs, ?_⟩
  have hz := (R_valid 0 hh).positive
  have hd := ((sectionZ_smooth.differentiable (by norm_num) _).hasDerivAt.comp h
    (R_h (b:=true) (s:=0) hh)).deriv
  change deriv (sectionZ ∘ R true 0) h < 0
  rw [hd]
  exact mul_neg_of_neg_of_pos (sectionZ_neg _) (inv_pos.mpr hz)

theorem line_injective : InjOn line.param Scalar.strip := by
  intro x hx y hy he
  have hu : R true 0 x = R true 0 y := (strictAnti_of_deriv_neg sectionZ_neg).injective he
  exact (A_R (b:=true) (s:=0) hx).symm.trans ((congrArg (A true 0) hu).trans (A_R hy))

def band (C : Scalar.Bounds H) : Band field Scalar.launch (Scalar.ret H) where
  line := line
  backward := false
  segment := fun _ hh => (first_segment C hh).choose
  initial := fun _ hh => (first_segment C hh).choose_spec.1
  terminal := fun _ hh => (first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨j,hj,he⟩
    have hmem : line.mark j ∈ path h '' Ioo 0 D :=
      (first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,hs'⟩ := hmem
    have hr := radius_mem C hh (Ioo_subset_Icc_self hs)
    have hz := R_mem (b:=true) (s:=0) (Scalar.launch_subset hj)
    rw [line, mark, path] at hs'
    exact avoids hs (lt_of_lt_of_le (by norm_num) hr.1) (lt_trans (by norm_num) hz.1) hs'
  isOpen := isOpen_Ioo
  injective := line_injective.mono Scalar.launch_subset
  regular := fun _ hh => (line_regular (Scalar.launch_subset hh)).1.contDiffWithinAt
  transverse := by
    intro h hh
    have hs := Scalar.launch_subset hh
    refine ⟨(line_regular hs).2.ne, ?_⟩
    rw [line, mark]
    exact transverse (radial_neg (R_valid 0 hs))

theorem band_point (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨0,⟨le_rfl,full_turn.le⟩,(first_segment C hh).choose_spec.1.trans
      (path_initial C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨D,⟨full_turn.le,le_rfl⟩,(first_segment C hh).choose_spec.2.1.trans
      (path_terminal C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    0 < (((band C).segment h hh).path t).2 ∧ 0 < Chart.ellipse (((band C).segment h hh).path t) := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side (radius_valid C hh hs)

/-- The energy stays uniformly close to the launch mark in physical time. -/
theorem band_energy (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy (line.mark h)| ≤ a^2*tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he, path, energy (radius_valid C hh hs), radius, A_R hm, mark_energy (Scalar.launch_subset hh)]
  have hid : ∀ z u v : ℝ, z - a^2*u - (z - a^2*v) = -(a^2*(u-v)) := by intros; ring
  rw [hid, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left (Scalar.drift C hh (time_mem hs)) (sq_nonneg a)

theorem band_tile (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ X u, tile X u ∧ 0 < u ∧
      Aux.toPlane (((band C).segment h hh).path t) = point X u := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he, path, location, Aux.to_from _ (L_pos s (radius h s)).ne']
  exact ⟨_,_, (radius_valid C hh hs).inside, stretch_pos _, rfl⟩

/-- At the opposite cut crossing the nominal radius is the center
offset plus the cube root of the height. The comparison estimate
leaves the true stretched coordinate below -0.01. -/
theorem opposite_radius (hh : h ∈ Scalar.strip) :
    1/100 ≤ R true Real.pi h - 63/100 := by
  have hf : Continuous (fun z : ℝ => z^3) := by fun_prop
  have hm : h ∈ Icc ((1/10:ℝ)^3) (4^3) := by
    constructor <;> linarith only [hh.1, hh.2]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (1/10:ℝ) ≤ 4) hf.continuousOn hm
  have hr : 63/100 + z ∈ J := by constructor <;> linarith only [hz.1, hz.2]
  have hy : 63/100 + (63/100 + z) * Real.cos Real.pi = -z := by rw [Real.cos_pi]; ring
  have ht : stretch false (-z) = 0 := by
    rw [stretch_nominal, max_eq_right (by linarith only [hz.1])]
    norm_num
  have ha : A false Real.pi (63/100 + z) = h := by
    simp only [A, Real.sin_pi, mul_zero, hy, ht, Energy.B0, et, Bool.false_eq_true, if_false,
      zero_mul, add_zero]
    linarith only [he]
  have hd := R_close (s:=Real.pi) hh hh (by simpa only [sub_self, abs_zero] using tiny_pos.le)
  rw [R_unique hh hr ha] at hd
  have hc : 10^160*tiny ≤ 1/1000 := by
    calc
      _ ≤ 10^160*(1/10^163) :=
        mul_le_mul_of_nonneg_left (tiny_le 163 (by decide)) (by positivity)
      _ ≤ 1/1000 := by norm_num
  linarith only [(abs_le.mp (hd.trans hc)).1, hz.1]

private theorem opposite_stretch (hr : 1/100 ≤ r) : stretch true (-r) < eps^2 := by
  have hlog : -(10^9) ≤ Real.log (eps^2) := by
    rw [Real.log_pow, eps_power, Real.log_pow]
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
    norm_num at he ⊢
    linarith only [he]
  have he : eta ≤ 1/10^16 := by
    have h := pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num : (1/100:ℝ) ≤ 1)) (by decide : 1 ≤ 100)
    rw [pow_one] at h
    exact (eta_small.le.trans h).trans (tiny_le 16 (by decide))
  have hrr : (1/100:ℝ)^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hr _
  have hrp : 0 ≤ r := le_trans (by norm_num) hr
  have hv := stretch_eq (-r)
  have ht := stretch_pos (-r)
  have h : stretch true (-r) / eta < eps^2 := by
    by_contra! hn
    have hk := mul_le_mul_of_nonneg_left
      (hlog.trans (Real.log_le_log (sq_pos_of_pos eps_pos) hn)) eta_pos.le
    linarith only [hk, he, hrr, hv, ht, mul_nonneg eta_pos.le hrp]
  exact ((div_lt_iff₀ eta_pos).mp h).trans_le
    (mul_le_of_le_one_right (sq_nonneg _) (he.trans (by norm_num)))

/-- Each trajectory passes exponentially close to the cut at the
opposite crossing of the extended section line. -/
theorem band_near_cut (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) :
    ∃ t ∈ Ioo 0 ((band C).segment h hh).T,
      |Chart.L (((band C).segment h hh).path t)| < eps^2 := by
  have hs : Real.pi ∈ Ioo 0 D := ⟨Real.pi_pos, by linarith only [Real.pi_pos]⟩
  have hm : path h Real.pi ∈ ((band C).segment h hh).path '' Ioo 0 ((band C).segment h hh).T :=
    (first_segment C hh).choose_spec.2.2.symm ▸ ⟨Real.pi, hs, rfl⟩
  obtain ⟨t,ht,he⟩ := hm
  refine ⟨t,ht,?_⟩
  rw [he, path, location, Chart.L, Aux.fromPlane, one_div_one_div, abs_of_pos (L_pos _ _),
    cart, L_value, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, ← neg_sub]
  exact opposite_stretch (opposite_radius (Scalar.mem C hh (time_mem (Ioo_subset_Icc_self hs))))

#print axioms band
#print axioms band_side
#print axioms band_energy
#print axioms band_near_cut

end
end Mid75.Upper.Physical
