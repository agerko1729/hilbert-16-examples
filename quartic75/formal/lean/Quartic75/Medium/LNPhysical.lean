import Quartic75.Medium.LNPhysicalPolar
import Quartic75.Medium.LNScalarBase
import Quartic75.Medium.LNDenom

/-!
# The lower-cap first returns in the physical quartic

Increasing s gives negative physical time. The band takes the
forward segment from the scalar return mark to the scalar launch
mark. All marks use the ray at s=0 in the auxiliary chart.
-/

namespace Mid75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (1/100:ℝ) 19
local notation "D" => (2*Real.pi)
variable {s r h : ℝ}

theorem deficit_eq (s r : ℝ) : deficit (cart s r) = A true s r :=
  stretch_deficit _ _

theorem energy (s r : ℝ) :
    Chart.energy (location s r) = Chart.T + eps*Real.log eps - a^2*A true s r := by
  have he := deficit_energy (cart s r) (L_neg s r).ne
  rw [deficit_eq, eq_div_iff (pow_ne_zero _ a_pos.ne')] at he
  unfold Chart.energy location
  linarith only [he]

theorem side (s : ℝ) (hr : r ∈ J) :
    (location s r).2 < 0 ∧ 0 < Chart.ellipse (location s r) := by
  refine ⟨one_div_neg.mpr (L_neg s r), ?_⟩
  change 0 < Chart.K (Aux.toPlane (location s r)).1 (Aux.toPlane (location s r)).2
  rw [location, Aux.to_from _ (L_neg s r).ne]
  have he := Geom.Lpos (b:=false) (A_tile (b:=true) (s:=s) hr)
  simpa only [Geom.L, Geom.sl, ep, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
    Geom.u, Geom.w, Chart.K, cart] using he

private theorem domain (s : ℝ) (hr : r ∈ J) :
    Chart.Q (cart s r).1 (cart s r).2 ≠ 0 ∧
    Chart.Kstar (cart s r).1 (cart s r).2 ≠ 0 ∧
    0 < Aux.thetaDen (cart s r).1 (cart s r).2 := by
  have h := A_tile (s:=s) (b:=true) hr
  exact ⟨(Geom.Zpos h).ne', (Geom.Lpos (b:=true) h).ne', thetaDen_pos h⟩

private theorem scale_theta (s r u v : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 (a*u) (-a^2*v) =
      u*P true (r*Real.sin s) (stretch true (r*Real.cos s)) +
      v*V true (r*Real.sin s) (stretch true (r*Real.cos s)) := by
  have h := theta_linear (cart s r).1 (cart s r).2 a 0 0 (-a^2) u v
  rw [mul_zero, mul_zero, add_zero, zero_add, mul_comm u a, mul_comm v (-a^2)] at h
  exact h

theorem radial_theta (s r : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 (radial s r).1 (radial s r).2 = p true s r := by
  dsimp only [radial]
  rw [mul_assoc, scale_theta]
  unfold p
  ring

theorem tangent_theta (s r d : ℝ) :
    Aux.theta (cart s r).1 (cart s r).2 (tangent s r d).1 (tangent s r d).2 =
      p true s r*d + w true s r := by
  dsimp only [tangent]
  rw [mul_assoc, scale_theta]
  unfold p w
  ring

/-- The denominator margin controls the sign of physical time. -/
theorem radial_form (s : ℝ) (hr : r ∈ J) :
    form (cart s r) (radial s r) =
      -a^2 * Aux.thetaDen (cart s r).1 (cart s r).2 * Denom true s r := by
  obtain ⟨hq,hk,ht⟩ := domain s hr
  have hA := d2_has ((A_smooth (b:=true) (s:=s) hr).differentiableAt (by norm_num))
  have hD : HasDerivAt (fun u => deficit (cart s u)) (d2 (A true) s r) r := by
    simp only [deficit_eq]
    exact hA
  rw [deficit_form (radial_D s r) hD (L_neg s r).ne hq hk ht.ne', radial_theta]
  rfl

theorem radial_neg (s : ℝ) (hr : r ∈ J) : form (cart s r) (radial s r) < 0 := by
  rw [radial_form s hr]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos a_pos)) (domain s hr).2.2)
    (denom_pos hr)

theorem multiplier_neg (s : ℝ) (hr : r ∈ J) : speed s r < 0 :=
  speed_neg (lt_of_lt_of_le (by norm_num) hr.1) (radial_neg s hr)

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
  have hr : u s ∈ J := Ioo_subset_Icc_self (R_mem hg)
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain s hr
  have hA := (A_smooth (b:=true) (s:=s) hr).differentiableAt (by norm_num)
  have hh : HasDerivAt (fun t => deficit (cart t (u t)))
      (d1 (A true) s (u s) + d2 (A true) s (u s)*d) s := by
    simpa only [deficit_eq,mul_one] using along hA (hasDerivAt_id' s) hu
  have hq' : d2 (A true) s (u s) ≠ 0 := by linarith only [A_lower (b:=true) (s:=s) hr]
  have hc : d1 (A true) s (u s) + d2 (A true) s (u s)*d +
      rho*(p true s (u s)*d+w true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hq' (denom_pos (b:=true) (s:=s) hr).ne'
  have hn : form (cart s (u s)) (tangent s (u s) d) = 0 := by
    rw [deficit_form (tangent_D hu) hh (L_neg s (u s)).ne hq hk ht.ne', tangent_theta,
      hc, mul_zero]
  exact location_D hu (radial_neg s hr) hn

/-! ## The first-return band -/

def line := lineFor (R true 0)
def radius (h s : ℝ) := R true s (Scalar.flow H h s)
def path (h s : ℝ) := location s (radius h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

private theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_mem (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 D) :
    radius h s ∈ J :=
  Ioo_subset_Icc_self (R_mem (Scalar.mem C hh (time_mem hs)))

theorem mark_energy (hh : h ∈ Scalar.strip) :
    Chart.energy (line.mark h) = Chart.T + eps * Real.log eps - a^2*h := by
  rw [line, mark, energy, A_R hh]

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
    ∃ c : Segment field, c.path 0 = line.mark (Scalar.ret H h) ∧
      c.path c.T = line.mark h ∧ c.path '' Ioo 0 c.T = path h '' Ioo 0 D := by
  let l := fun s => speed s (radius h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (b:=true) hm hd).continuousAt
      (radial_neg s (radius_mem C hh hs)).ne).continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, l s < 0 := fun s hs => multiplier_neg s (radius_mem C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path h) (l s • field (path h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  simpa only [path_initial C hh, path_terminal C hh] using segment_neg full_turn hc hp hd

theorem line_regular (hh : h ∈ Scalar.strip) :
    ContDiffAt ℝ 1 line.param h ∧ 0 < deriv line.param h := by
  have hs : ContDiffAt ℝ 1 (R true 0) h :=
    (R_smooth (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  refine ⟨sectionZ_smooth.contDiffAt.comp h hs, ?_⟩
  have hr := Ioo_subset_Icc_self (R_mem (b:=true) (s:=0) hh)
  have hz : 0 < d2 (A true) 0 (R true 0 h) := by
    linarith only [A_lower (b:=true) (s:=0) hr]
  have hd := ((sectionZ_smooth.differentiable (by norm_num) _).hasDerivAt.comp h
    (R_h (b:=true) (s:=0) hh)).deriv
  change 0 < deriv (sectionZ ∘ R true 0) h
  rw [hd]
  exact mul_pos (sectionZ_pos _) (inv_pos.mpr hz)

theorem line_injective : InjOn line.param Scalar.strip := by
  intro x hx y hy he
  have hu : R true 0 x = R true 0 y := (strictMono_of_deriv_pos sectionZ_pos).injective he
  exact (A_R (b:=true) (s:=0) hx).symm.trans ((congrArg (A true 0) hu).trans (A_R hy))

def band (C : Scalar.Bounds H) : Band field Scalar.launch (Scalar.ret H) where
  line := line
  backward := true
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
    refine ⟨(line_regular hs).2.ne', ?_⟩
    rw [line, mark]
    exact transverse (radial_neg 0 (Ioo_subset_Icc_self (R_mem hs)))

theorem band_point (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨D,⟨full_turn.le,le_rfl⟩,(first_segment C hh).choose_spec.1.trans
      (path_terminal C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨0,⟨le_rfl,full_turn.le⟩,(first_segment C hh).choose_spec.2.1.trans
      (path_initial C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    (((band C).segment h hh).path t).2 < 0 ∧ 0 < Chart.ellipse (((band C).segment h hh).path t) := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side s (radius_mem C hh hs)

/-- The energy stays uniformly close to the launch mark in physical time. -/
theorem band_energy (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy (line.mark h)| ≤ a^2*tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he, path, energy, radius, A_R hm, mark_energy (Scalar.launch_subset hh)]
  have hid : ∀ z u v : ℝ, z - a^2*u - (z - a^2*v) = -(a^2*(u-v)) := by intros; ring
  rw [hid, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left (Scalar.drift C hh (time_mem hs)) (sq_nonneg a)

theorem band_tile (C : Scalar.Bounds H) (hh : h ∈ Scalar.launch) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ X u, tile X u ∧ 0 < u ∧
      Aux.toPlane (((band C).segment h hh).path t) = point X u := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he, path, location, Aux.to_from _ (L_neg s (radius h s)).ne]
  exact ⟨_,_, A_tile (b:=true) (s:=s) (radius_mem C hh hs), stretch_pos _, rfl⟩

private theorem opposite_stretch {r : ℝ} (hr : 1/100 ≤ r) :
    a^2 * stretch true (-r) < eps^2 := by
  have hlog : -(5*10^8) ≤ Real.log eps := by
    rw [eps_power, Real.log_pow]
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
  have h : stretch true (-r) / eta < eps := by
    by_contra! hn
    have hk := mul_le_mul_of_nonneg_left (hlog.trans (Real.log_le_log eps_pos hn)) eta_pos.le
    linarith only [hk,he,hrr,hv,ht,mul_nonneg eta_pos.le hrp]
  rw [div_lt_iff₀ eta_pos, eta, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos a_pos)] at h
  linarith only [h]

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
  rw [he, path, location, Chart.L, Aux.fromPlane, one_div_one_div, abs_of_neg (L_neg _ _),
    cart, L_value, Real.cos_pi, mul_neg_one, neg_mul, neg_neg]
  exact opposite_stretch (radius_mem C hh (Ioo_subset_Icc_self hs)).1

#print axioms band
#print axioms band_side
#print axioms band_energy
#print axioms band_near_cut

end
end Mid75.Physical
