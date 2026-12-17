import Quartic77.Full.FOApprox

/-! # Simple fixed points from the corrected displacement -/
namespace Full77.Rescale
open Quartic77.Fixed Set Filter
open scoped Topology
open Quartic77.Tangency (ordinaryWindow ordinary)
noncomputable section
set_option autoImplicit false

/-- The numerical check and the dynamical estimates can be developed independently. -/
structure Control : Prop where
  flow : Scalar.Bounds D
  density : Scalar.Bounds F
  period_eq : ∀ h ∈ strip, Scalar.nominal F h = period h
  vertical : ∀ h ∈ strip, 0 < deriv (E 0) h
  displacement : ∀ h ∈ Scalar.launch, Scalar.disp D F h = (E 0 (Scalar.ret D h)-E 0 h)/(sigma*eps)

structure Fixed (i : Fin 20) (h : ℝ) : Prop where
  mem : h ∈ Scalar.launch
  window : label (ordinaryWindow i).left < h ∧ h < label (ordinaryWindow i).right
  fixed : Scalar.ret D h = h
  strict : HasStrictDerivAt (Scalar.ret D) (deriv (Scalar.ret D) h) h
  pos : 0 < deriv (Scalar.ret D) h
  ne : deriv (Scalar.ret D) h ≠ 1

variable {h z : ℝ}

private theorem budget : 1/G^40 ≤ 1/10^350 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact (G_ge 350 (by decide)).trans (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))

namespace Control
variable (C : Control)
include C

private theorem nominal (hh : h ∈ Scalar.launch) : period =ᶠ[𝓝 h] Scalar.nominal F := by
  filter_upwards [isOpen_Ioo.mem_nhds hh] with s hs
  exact (C.period_eq s (Scalar.launch_subset hs)).symm

theorem period_diff (hh : h ∈ Scalar.launch) : DifferentiableAt ℝ period h :=
  (Scalar.nominal_deriv C.density hh).differentiableAt.congr_of_eventuallyEq (C.nominal hh)

private theorem disp_diff (hh : h ∈ Scalar.launch) : DifferentiableAt ℝ (Scalar.disp D F) h :=
  (Scalar.disp_deriv C.flow C.density hh).differentiableAt

theorem gap (hz : z ∈ interval) :
    CertReal.Close (1/10^20) (normalized (Scalar.disp D F)) (normalized period) z := by
  have hh := label_mem hz
  have hn := C.nominal hh
  constructor
  · have he := (Scalar.value_error C.flow C.density hh).le.trans budget
    rw [← hn.self_of_nhds] at he
    simpa only [normalized,mul_one] using scaled_gap he (by norm_num : |(1:ℝ)| ≤ 2)
  · have he := (Scalar.slope_error C.flow C.density hh).le.trans budget
    rw [← hn.deriv_eq] at he
    rw [(normalized_has (C.disp_diff hh)).deriv,(normalized_has (C.period_diff hh)).deriv]
    exact scaled_gap he (label_coeff hz)

theorem close (A : Evidence) (i : Fin 20) :
    Quartic77.Tangency.Close (ordinaryWindow i) (ordinary weight) (normalized (Scalar.disp D F)) := by
  let w := ordinaryWindow i
  have inside : Icc w.left w.right ⊆ interval := range_window i
  have hp := (Quartic77.Tangency.ordinary_tests i weight_lower).width
  have h (x : ℝ) (hx : x ∈ Icc w.left w.right) :
      CertReal.Close w.tol (normalized (Scalar.disp D F)) (ordinary weight) x := by
    obtain ⟨ga,gb⟩ := C.gap (inside hx)
    obtain ⟨ha,hb⟩ := A x (inside hx)
    have he := (Quartic77.Tangency.ordinary_tolerance i hx).le
    have ht : 0 ≤ x^20 := by positivity
    change _ ≤ w.tol at he
    constructor
    · linarith only [ga,ha,he,ht,abs_sub_le (normalized (Scalar.disp D F) x)
        (normalized period x) (ordinary weight x)]
    · linarith only [gb,hb,he,ht,abs_sub_le (deriv (normalized (Scalar.disp D F)) x)
        (deriv (normalized period) x) (deriv (ordinary weight) x)]
  exact ⟨fun x hx => (normalized_has (C.disp_diff (label_mem (inside hx)))).continuousAt.continuousWithinAt,
    (h w.left ⟨le_rfl,hp.le⟩).val,(h w.right ⟨hp.le,le_rfl⟩).val,
    fun x hx _ => ⟨1,one_pos,by simpa only [one_mul] using (h x ⟨hx.1.le,hx.2.le⟩).der⟩⟩

private theorem energy_diff (hh : h ∈ strip) : DifferentiableAt ℝ (E 0) h :=
  differentiableAt_of_deriv_ne_zero (C.vertical _ hh).ne'

private theorem energy_injective : InjOn (E 0) strip := by
  have hm : StrictMonoOn (E 0) strip :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun _ hh => (C.energy_diff hh).continuousAt.continuousWithinAt)
      (fun _ hh => C.vertical _ (interior_subset hh))
  exact hm.injOn

theorem fixed (hh : h ∈ Scalar.launch) (he : Scalar.disp D F h = 0) : Scalar.ret D h = h := by
  rw [C.displacement h hh] at he
  have hz := (div_eq_zero_iff.mp he).resolve_right (mul_pos sigma_pos eps_pos).ne'
  exact C.energy_injective (Scalar.mem C.flow hh Scalar.end_time) (Scalar.launch_subset hh) (sub_eq_zero.mp hz)

/-- At a fixed point the two section-energy derivatives are taken at
the same height. Multiplier one would make the corrected test stationary. -/
theorem multiplier (hh : h ∈ Scalar.launch) (hf : Scalar.ret D h = h)
    (he : deriv (Scalar.disp D F) h ≠ 0) : deriv (Scalar.ret D) h ≠ 1 := by
  intro hv
  have hu := (C.energy_diff (Scalar.launch_subset hh)).hasDerivAt
  have hu' : HasDerivAt (E 0) (deriv (E 0) h) (Scalar.ret D h) := by rw [hf]; exact hu
  have hd := (Scalar.ret_smooth C.flow hh).differentiableAt_one.hasDerivAt
  have ha := ((hu'.comp h hd).sub hu).div_const (sigma*eps)
  have hb : Scalar.disp D F =ᶠ[𝓝 h] fun x => (E 0 (Scalar.ret D x)-E 0 x)/(sigma*eps) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with y hy
    exact C.displacement y hy
  have hc := (ha.congr_of_eventuallyEq hb).deriv
  rw [hv,mul_one,sub_self,zero_div] at hc
  exact he hc

theorem fixed_points (A : Evidence) :
    ∃ q : Fin 20 → ℝ, StrictMono q ∧ ∀ i, Fixed i (q i) := by
  choose r hr using fun i => (Quartic77.Tangency.ordinary_tests i weight_lower).transfer (C.close A i)
  have hm (i) : r i ∈ interval := range_window i (Ioo_subset_Icc_self (hr i).inside)
  have inc : StrictMono r := by
    intro i j h
    exact (hr i).inside.2.trans ((Quartic77.Tangency.ordinary_separated h).trans (hr j).inside.1)
  refine ⟨fun i => label (r i),fun i j hij => label_lt (hm i) (inc hij),?_⟩
  intro i
  have hh := label_mem (hm i)
  have hz := (hr i).zero
  unfold normalized at hz
  have he := C.fixed hh ((div_eq_zero_iff.mp hz).resolve_right size_pos.ne')
  have hp : deriv (Scalar.disp D F) (label (r i)) ≠ 0 := by
    intro hz'
    apply (hr i).nonzero
    rw [(normalized_has (C.disp_diff hh)).deriv,hz',zero_mul,zero_div]
  have hleft := range_window i ⟨le_rfl,((hr i).inside.1.trans (hr i).inside.2).le⟩
  exact ⟨hh,⟨label_lt hleft (hr i).inside.1,label_lt (hm i) (hr i).inside.2⟩,he,
    (Scalar.ret_smooth C.flow hh).hasStrictDerivAt (by norm_num),Scalar.ret_pos C.flow hh,
    C.multiplier hh he hp⟩

end Control
end
end Full77.Rescale
