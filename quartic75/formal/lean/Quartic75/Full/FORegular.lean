import Quartic75.Full.FOApprox

/-! # Simple fixed points from the corrected displacement -/
namespace Full75.Rescale
open Quartic75 Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The numerical check and the dynamical estimates can be developed independently. -/
structure Control : Prop where
  flow : Scalar.Bounds D
  density : Scalar.Bounds F
  period_eq : ∀ h ∈ strip, Scalar.nominal F h = period h
  vertical : ∀ h ∈ strip, 0 < deriv (E 0) h
  displacement : ∀ h ∈ Scalar.launch, Scalar.disp D F h = (E 0 (Scalar.ret D h)-E 0 h)/(sigma*eps)

structure Fixed (i : Fin 16) (h : ℝ) : Prop where
  mem : h ∈ Scalar.launch
  window : label (Cheb.left i) < h ∧ h < label (Cheb.right i)
  fixed : Scalar.ret D h = h
  strict : HasStrictDerivAt (Scalar.ret D) (deriv (Scalar.ret D) h) h
  pos : 0 < deriv (Scalar.ret D) h
  ne : deriv (Scalar.ret D) h ≠ 1

variable {h z : ℝ}

private theorem budget : 1/G^40 ≤ 1/10^350 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact (G_ge 350 (by decide)).trans (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))

private theorem coeff (hz : |z| ≤ 999/1000) : |4*a^2*shift z| ≤ 1 := by
  have hl : 0 ≤ 4*a^2 := by positivity
  have hu : 4*a^2 ≤ 1 := by nlinarith only [a_bounds.1,a_bounds.2]
  rw [abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_right hl (shift_abs hz)).trans hu

namespace Control
variable (C : Control)
include C

private theorem nominal (hh : h ∈ Scalar.launch) : period =ᶠ[𝓝 h] Scalar.nominal F := by
  filter_upwards [isOpen_Ioo.mem_nhds hh] with s hs
  exact (C.period_eq s (Scalar.launch_subset hs)).symm

private theorem period_diff (hh : h ∈ Scalar.launch) : DifferentiableAt ℝ period h :=
  (Scalar.nominal_deriv C.density hh).differentiableAt.congr_of_eventuallyEq (C.nominal hh)

private theorem disp_diff (hh : h ∈ Scalar.launch) : DifferentiableAt ℝ (Scalar.disp D F) h :=
  (Scalar.disp_deriv C.flow C.density hh).differentiableAt

private theorem gap (hz : |z| ≤ 999/1000) :
    CertReal.Close (1/1000000) (normalized (Scalar.disp D F)) (normalized period) z := by
  have hh := label_mem hz
  have hn := C.nominal hh
  constructor
  · have he := (Scalar.value_error C.flow C.density hh).le.trans budget
    rw [← hn.self_of_nhds] at he
    simpa only [normalized,mul_one] using scaled_gap he (by norm_num : |(1:ℝ)| ≤ 1)
  · have he := (Scalar.slope_error C.flow C.density hh).le.trans budget
    rw [← hn.deriv_eq] at he
    rw [(normalized_has (C.disp_diff hh)).deriv,(normalized_has (C.period_diff hh)).deriv]
    exact scaled_gap he (coeff hz)

theorem close (A : Evidence) : Cheb.Close (normalized (Scalar.disp D F)) where
  diff := fun z hz => (normalized_has (C.disp_diff (label_mem hz))).differentiableAt
  value := by
    intro z hz
    have ha := (C.gap hz).val
    have hb := (A.close hz (C.period_diff (label_mem hz))).val
    linarith only [ha,hb,abs_sub_le (normalized (Scalar.disp D F) z) (normalized period z) (Cheb.T16 z)]
  slope := by
    intro z hz
    have ha := (C.gap hz).der
    have hb := (A.close hz (C.period_diff (label_mem hz))).der
    linarith only [ha,hb,abs_sub_le (deriv (normalized (Scalar.disp D F)) z)
      (deriv (normalized period) z) (deriv Cheb.T16 z)]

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
    ∃ q : Fin 16 → ℝ, StrictMono q ∧ ∀ i, Fixed i (q i) := by
  obtain ⟨r,hr,hf⟩ := (C.close A).simple_roots
  have hm (i) := Cheb.in_domain (Ioo_subset_Icc_self (hf i).1)
  refine ⟨fun i => label (r i),fun i j hij => label_lt (hm i) (hr hij),?_⟩
  intro i
  have hh := label_mem (hm i)
  have hz := (hf i).2.1
  have hz' : Scalar.disp D F (label (r i)) = 0 := by
    unfold normalized at hz
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right size_pos.ne')
  have he := C.fixed hh hz'
  have hp : deriv (Scalar.disp D F) (label (r i)) ≠ 0 := by
    intro zero
    have hu := (hf i).2.2.1
    rw [(normalized_has (C.disp_diff hh)).deriv,zero,zero_mul,neg_zero,zero_div,abs_zero] at hu
    linarith only [hu]
  have hleft := Cheb.in_domain (i:=i) ⟨le_rfl,(Cheb.window i).2.1.le⟩
  exact ⟨hh,⟨label_lt hleft (hf i).1.1,label_lt (hm i) (hf i).1.2⟩,he,
    (Scalar.ret_smooth C.flow hh).hasStrictDerivAt (by norm_num),Scalar.ret_pos C.flow hh,
    C.multiplier hh he hp⟩

#print axioms fixed_points
end Control
end
end Full75.Rescale
