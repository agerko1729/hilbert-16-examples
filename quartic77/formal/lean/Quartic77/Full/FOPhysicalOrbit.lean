import Quartic77.Full.FOPhysicalSpeed
import Quartic77.Full.FOScalarBase

/-! # A first return on the full oval, directed backwards in physical time -/
namespace Full77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
local notation "Ω" => 2*Real.pi
variable {h s : ℝ}

def path (h s : ℝ) := location s (Scalar.flow D h s)
def Admissible : Prop := ∀ s h, h ∈ strip → Valid s h

private theorem full_turn : 0 < Ω := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 Ω) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1,hs.2.trans_lt Scalar.end_time.2⟩

namespace Admissible
variable (A : Admissible) (C : Scalar.Bounds D)
include A C

theorem path_valid (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 Ω) : Valid s (Scalar.flow D h s) :=
  A _ _ (Scalar.mem C hh (time_mem hs))

theorem path_initial (hh : h ∈ Scalar.launch) : path h 0 = line.mark h := by
  rw [path,Scalar.initial C hh,mark_eq (A 0 h (Scalar.launch_subset hh)).Lpos.ne']

theorem path_terminal (hh : h ∈ Scalar.launch) : path h Ω = line.mark (Scalar.ret D h) := by
  have hv : Valid 0 (Scalar.ret D h) := A 0 _ (Scalar.mem C hh Scalar.end_time)
  rw [path,location_period,mark_eq hv.Lpos.ne']
  rfl

theorem first_segment (hh : h ∈ Scalar.launch) :
    ∃ c : Segment field, c.path 0 = line.mark (Scalar.ret D h) ∧ c.path c.T = line.mark h ∧
      c.path '' Ioo 0 c.T = path h '' Ioo 0 Ω := by
  let l := fun s => speed s (Scalar.flow D h s)
  have hc : ContinuousOn l (Icc 0 Ω) := fun _ hs =>
    ((A.path_valid C hh hs).speed_cont (Scalar.ode C hh (time_mem hs)).continuousAt).continuousWithinAt
  have hn : ∀ s ∈ Icc 0 Ω, l s < 0 := fun _ hs => (A.path_valid C hh hs).speed_neg
  have hd : ∀ s ∈ Icc 0 Ω, HasDerivAt (path h) (l s • field (path h s)) s :=
    fun _ hs => (A.path_valid C hh hs).trajectory (Scalar.ode C hh (time_mem hs))
  obtain ⟨c,h0,hD,he⟩ := segment_neg full_turn hc hn hd
  exact ⟨c,h0.trans (A.path_terminal C hh),hD.trans (A.path_initial C hh),he⟩

omit C in
theorem injective : InjOn line.param strip := by
  have hg : StrictAntiOn param strip := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun _ hh => (A 0 _ hh).regular.1.continuousAt.continuousWithinAt)
    exact fun _ hh => (A 0 _ (interior_subset hh)).regular.2.1
  exact hg.injOn

def band : Band field Scalar.launch (Scalar.ret D) where
  line := line
  backward := true
  segment := fun _ hh => (A.first_segment C hh).choose
  initial := fun _ hh => (A.first_segment C hh).choose_spec.1
  terminal := fun _ hh => (A.first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨k,hk,he⟩
    have hp : line.mark k ∈ path h '' Ioo 0 Ω :=
      (A.first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,he⟩ := hp
    have hv := A.path_valid C hh (Ioo_subset_Icc_self hs)
    have hh' := A 0 k (Scalar.launch_subset hk)
    rw [mark_eq hh'.Lpos.ne',path] at he
    exact avoids hs (ang_good.lam_pos s (strip_band hv.mem))
      (ang_good.lam_pos 0 (strip_band hh'.mem)) hv.Lpos.ne' hh'.Lpos.ne' he
  isOpen := isOpen_Ioo
  injective := A.injective.mono Scalar.launch_subset
  regular := fun _ hh => (A 0 _ (Scalar.launch_subset hh)).regular.1.contDiffWithinAt
  transverse := by
    intro h hh
    have v := (A 0 h (Scalar.launch_subset hh)).regular
    exact ⟨v.2.1.ne,v.2.2⟩

theorem band_point (hh : h ∈ Scalar.launch) {t : ℝ} (ht : t ∈ Icc 0 ((A.band C).segment h hh).T) :
    ∃ s ∈ Icc 0 Ω, ((A.band C).segment h hh).path t = path h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨Ω,⟨full_turn.le,le_rfl⟩,(A.first_segment C hh).choose_spec.1.trans (A.path_terminal C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨0,⟨le_rfl,full_turn.le⟩,(A.first_segment C hh).choose_spec.2.1.trans (A.path_initial C hh).symm⟩
  have hm : ((A.band C).segment h hh).path t ∈ path h '' Ioo 0 Ω := by
    rw [← (A.first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_geometry (hh : h ∈ Scalar.launch) {t : ℝ} (ht : t ∈ Icc 0 ((A.band C).segment h hh).T) :
    let p := ((A.band C).segment h hh).path t
    Chart.T < Chart.energy p ∧ 0 < Chart.ellipse p ∧ 1/10^51 < Chart.L p ∧
      |Chart.energy p-(Chart.T+h)| ≤ 2*tiny := by
  obtain ⟨s,hs,he⟩ := A.band_point C hh ht
  rw [he,path]
  have hv := A.path_valid C hh hs
  refine ⟨hv.side.1,hv.side.2,hv.clearance,?_⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hv.energy
  obtain ⟨ha,hb⟩ := abs_le.mp (Scalar.drift C hh (time_mem hs))
  rw [abs_le]
  constructor <;> linarith only [hl,hr,ha,hb]

#print axioms band
#print axioms band_geometry
end Admissible
end
end Full77.Physical
