import Quartic77.Upper.Full.Segment
import Quartic77.Upper.Full.Long

/-! Capture a cycle meeting an arbitrary ray in the certified short strip. -/
namespace Full77.Upper
open Set Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600
variable {s h : ℝ} {Γ : Set Plane}

def turn := Icc (0:ℝ) (2*Real.pi)
def near := Icc (1/10^46:ℝ) (1/10^23)
def pad := Icc (1/10^47:ℝ) (1/10^22)

theorem pad_launch (hh : h∈pad) : h∈Scalar.launch := by constructor <;> linarith only [hh.1,hh.2]

theorem near_pad (hh : h∈near) : h∈pad := by constructor <;> linarith only [hh.1,hh.2]

theorem across (hs : s∈turn) (hh : h∈near) : ∃ k∈pad, Scalar.flow D k s=h := by
  have st := Physical.time_mem hs
  have h₁ := Scalar.drift D_bounds (pad_launch (show 1/10^47∈pad by norm_num [pad])) st
  have h₂ := Scalar.drift D_bounds (pad_launch (show 1/10^22∈pad by norm_num [pad])) st
  have he := tiny_le 50 (by decide)
  have hb : h∈Icc (Scalar.flow D (1/10^47) s) (Scalar.flow D (1/10^22) s) :=
    ⟨by linarith only [(abs_le.mp h₁).2,he,hh.1],by linarith only [(abs_le.mp h₂).1,he,hh.2]⟩
  have hc : ContinuousOn (fun k => Scalar.flow D k s) pad :=
    fun _ hk => (Scalar.label_cont D_bounds (pad_launch hk) st).continuousWithinAt
  exact intermediate_value_Icc (by norm_num) hc hb

theorem path_fixed (hΓ : PeriodicOrbit field Γ) (hs : s∈turn) (hh : h∈Scalar.launch)
    (hm : Physical.path h s ∈ Γ) :
    Scalar.ret D h=h ∧ Physical.line.mark h ∈ Γ := by
  have ha := Physical.admissible
  obtain ⟨c,hc,hd,he⟩ := ha.first_segment D_bounds hh
  have ht : ∃ t∈Icc 0 c.T, c.path t ∈ Γ := by
    rcases hs.1.eq_or_lt with rfl|hl
    · rw [ha.path_initial D_bounds hh] at hm
      exact ⟨_,⟨c.time_pos.le,le_rfl⟩,hd.symm ▸ hm⟩
    rcases hs.2.eq_or_lt with hr|hr
    · rw [hr,ha.path_terminal D_bounds hh] at hm
      exact ⟨_,⟨le_rfl,c.time_pos.le⟩,hc.symm ▸ hm⟩
    have hv : Physical.path h s ∈ c.path '' Ioo 0 c.T := by rw [he];exact ⟨s,⟨hl,hr⟩,rfl⟩
    obtain ⟨t,ht,heq⟩ := hv
    exact ⟨t,Ioo_subset_Icc_self ht,heq.symm ▸ hm⟩
  obtain ⟨t,ht,hm⟩ := ht
  have hk := Quartic77.Upper.segment_subset field_lipschitz hΓ ht hm
  have hm₀ := hc ▸ hk 0 ⟨le_rfl,c.time_pos.le⟩
  have hm₁ := hd ▸ hk c.T ⟨c.time_pos.le,le_rfl⟩
  have hu : Scalar.ret D h ∈ strip := Scalar.mem D_bounds hh Scalar.end_time
  have hv : ContinuousOn Physical.line.param strip :=
    fun _ hz => (ha 0 _ hz).regular.1.continuousAt.continuousWithinAt
  exact ⟨Quartic77.Upper.line_unique field_lipschitz hΓ ordConnected_Ioo hv ha.injective
    (fun _ hz => (ha 0 _ hz).regular.2.2) hu (Scalar.launch_subset hh) hm₀ hm₁,hm₁⟩

theorem launch_nominal (hh : h∈Scalar.launch) (he : Scalar.ret D h=h) :
    |Scalar.nominal F h| ≤ 1/10^350 := by
  have hb : 1/G^40 ≤ 1/10^350 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (G_ge 350 (by decide)).trans (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))
  have hv := (Scalar.value_error D_bounds F_bounds hh).le.trans hb
  rwa [disp_eq hh,he,sub_self,zero_div,zero_sub,abs_neg] at hv

theorem launch_capture (hh : h∈pad) (he : Scalar.ret D h=h) : h∈shortFixed := by
  have hv := (le_abs_self _).trans (launch_nominal (pad_launch hh) he)
  have hl : 1/10^5000 ≤ h := by
    refine le_trans ?_ hh.1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  refine ⟨⟨?_,?_⟩,he⟩
  · by_contra! hn
    linarith only [nominal_at hl hn.le,hv]
  · by_contra! hn
    linarith only [nominal_bridge hn.le hh.2,hv]

def found : Set (Set Plane) :=
  {Γ | PeriodicOrbit field Γ ∧ ∃ h∈shortFixed, Physical.line.mark h∈Γ}

theorem found_count : found.encard ≤ 20 := by
  obtain ⟨v,_,hm⟩ := twenty_images_of_evidence period_checked
  choose q hq hp _ using fun i => (hm i).window
  have hs : found ⊆ range v := by
    rintro Γ ⟨hΓ,h,hx,he⟩
    rw [fixed_set hq] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,PeriodicOrbit.eq_of_mem field_lipschitz (hm i).mem.1.1.1 hΓ (hp i) he⟩
  refine (encard_le_encard hs).trans ?_
  rw [←image_univ]
  exact (encard_image_le _ _).trans_eq (by simp)

theorem ray_capture (hΓ : PeriodicOrbit field Γ) (hs : s∈turn) (hh : h∈near)
    (hm : Physical.location s h ∈ Γ) : Γ ∈ found := by
  obtain ⟨k,hk,hf⟩ := across hs hh
  have ha : Physical.path k s ∈ Γ := by rwa [Physical.path,hf]
  obtain ⟨hv,hp⟩ := path_fixed hΓ hs (pad_launch hk) ha
  exact ⟨hΓ,k,launch_capture hk hv,hp⟩

end
end Full77.Upper
