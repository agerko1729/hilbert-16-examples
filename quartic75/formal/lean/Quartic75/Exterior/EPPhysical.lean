import Quartic75.Exterior.EPPhysicalOrbit
import Quartic75.Exterior.EPPhysicalSpeed

/-!
# Forward first returns on both peak sheets

Physical time increases with angle. The radial coordinate at angle
zero identifies the outer half of the section, so the other crossing
of the full line lies outside the marked set.
-/
namespace Peak75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false
local notation "D" => (2*Real.pi)
variable {j : Bool} {s h : ℝ}

def line (j : Bool) := lineFor j (R j true 0)
def radius (j : Bool) (h s : ℝ) := R j true s (Scalar.flow (H j) h s)
def path (j : Bool) (h s : ℝ) := location j s (radius j h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_valid (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) (hs : s ∈ Icc 0 D) :
    Valid j s (radius j h s) := R_valid s (Scalar.mem C hh (time_mem hs))

theorem line_mark (hh : h ∈ Scalar.strip j) :
    (line j).mark h = location j 0 (R j true 0 h) := mark (R_tile hh)

theorem mark_energy (hh : h ∈ Scalar.strip j) :
    Chart.energy ((line j).mark h) = F0 + (if j then 0 else eps*Real.log eps) - h := by
  rw [line_mark hh,energy (R_tile hh),A_R hh,base]

theorem path_initial (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h 0 = (line j).mark h := by
  rw [path,radius,Scalar.initial C hh,line_mark (Scalar.launch_subset hh)]

theorem path_terminal (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h D = (line j).mark (Scalar.ret (H j) h) := by
  have hm := Scalar.mem C hh Scalar.end_time
  have he := R_period (b:=true) (s:=0) hm
  rw [zero_add] at he
  rw [path,radius,he,location_period,Scalar.ret,line_mark hm]

theorem first_segment (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    ∃ a : Segment field, a.path 0 = (line j).mark h ∧
      a.path a.T = (line j).mark (Scalar.ret (H j) h) ∧
      a.path '' Ioo 0 a.T = path j h '' Ioo 0 D := by
  let l := fun s => speed j s (radius j h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hv := radius_valid C hh hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (b:=true) hm hd).continuousAt hv.inside
      (radial_pos hv).ne').continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, 0 < l s := fun _ hs => multiplier_pos (radius_valid C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path j h) (l s • field (path j h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  obtain ⟨a,h0,hD,he⟩ := segment_pos full_turn hc hp hd
  exact ⟨a,h0.trans (path_initial C hh),hD.trans (path_terminal C hh),he⟩

theorem line_regular (hh : h ∈ Scalar.strip j) :
    ContDiffAt ℝ 1 (line j).param h ∧ deriv (line j).param h ≠ 0 := by
  have hv := R_valid 0 hh
  have hs : ContDiffAt ℝ 1 (R j true 0) h :=
    (R_smooth (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  have hf := sectionZ_smooth hv.inside
  refine ⟨hf.comp h hs, ?_⟩
  have hd := (hf.differentiableAt_one.hasDerivAt.comp h (R_h (b:=true) (s:=0) hh)).deriv
  change deriv (sectionZ j ∘ R j true 0) h ≠ 0
  rw [hd]
  exact mul_ne_zero (sectionZ_regular hv.inside) (inv_ne_zero hv.growth.ne')

theorem line_injective (j : Bool) : InjOn (line j).param (Scalar.strip j) := by
  intro x hx y hy he
  have hm : (line j).mark x = (line j).mark y := by rw [Line.mark,Line.mark,he]
  have hv := congrArg Chart.energy hm
  rw [mark_energy hx,mark_energy hy] at hv
  exact sub_right_inj.mp hv

def band (C : Scalar.Bounds j (H j)) : Band field (Scalar.launch j) (Scalar.ret (H j)) where
  line := line j
  backward := false
  segment := fun _ hh => (first_segment C hh).choose
  initial := fun _ hh => (first_segment C hh).choose_spec.1
  terminal := fun _ hh => (first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨q,hq,he⟩
    have hmem : (line j).mark q ∈ path j h '' Ioo 0 D :=
      (first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,hs'⟩ := hmem
    have hv := radius_valid C hh (Ioo_subset_Icc_self hs)
    have hz := R_valid 0 (Scalar.launch_subset hq)
    rw [line_mark (Scalar.launch_subset hq),path] at hs'
    exact avoids hs hv.inside hz.inside hv.positive hz.positive hs'
  isOpen := isOpen_Ioo
  injective := (line_injective j).mono Scalar.launch_subset
  regular := fun _ hh => (line_regular (Scalar.launch_subset hh)).1.contDiffWithinAt
  transverse := by
    intro h hh
    have hs := Scalar.launch_subset hh
    have hv := R_valid 0 hs
    refine ⟨(line_regular hs).2, ?_⟩
    rw [line_mark hs]
    exact transverse hv.inside (radial_pos hv)

theorem band_point (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path j h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨0,⟨le_rfl,full_turn.le⟩,
      (first_segment C hh).choose_spec.1.trans (path_initial C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨D,⟨full_turn.le,le_rfl⟩,
      (first_segment C hh).choose_spec.2.1.trans (path_terminal C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path j h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    (if j then 0 < (((band C).segment h hh).path t).2 else (((band C).segment h hh).path t).2 < 0) ∧
      Chart.ellipse (((band C).segment h hh).path t) < 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side (radius_valid C hh hs).inside

theorem band_W (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    let p := ((band C).segment h hh).path t
    if j then 0 < Aux.W (Chart.X p) (Chart.Y p) else Aux.W (Chart.X p) (Chart.Y p) < 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact sheet (radius_valid C hh hs).inside

theorem band_energy (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy ((line j).mark h)| ≤ tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm,base,
    mark_energy (Scalar.launch_subset hh),sub_sub_sub_cancel_left,abs_sub_comm]
  exact Scalar.drift C hh (time_mem hs)

theorem base_bounds (j : Bool) : -(1/2) < base j ∧ base j ≤ 0 := by
  have hs : eps ≤ 1/10^16 := by
    have h := pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num : (1/100:ℝ) ≤ 1)) (by decide : 1 ≤ 10)
    rw [pow_one] at h
    exact (eps_small.le.trans h).trans (tiny_le 16 (by decide))
  have hl : -(5*10^8) ≤ Real.log eps := by
    rw [eps_power,Real.log_pow]
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
    norm_num at he ⊢
    linarith only [he]
  have h1 := mul_le_mul_of_nonneg_left hl eps_pos.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos eps_pos.le
    (Real.log_nonpos eps_pos.le (hs.trans (by norm_num)))
  cases j <;> simp only [base,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [F0_bounds.1,F0_bounds.2,h1,h2,hs]

theorem band_height (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    Chart.energy (((band C).segment h hh).path t) ∈ Ioo (-3) 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm]
  have hu : hi j ≤ 22/10 := by cases j <;> norm_num [hi]
  constructor <;> linarith only [hm.1,hm.2,hu,(base_bounds j).1,(base_bounds j).2]

#print axioms band
#print axioms band_side
#print axioms band_W
#print axioms band_energy
#print axioms band_height
end
end Peak75.Physical
