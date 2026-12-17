import Quartic75.Exterior.ARAxisBase
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Local differentiability of the two annular inverse branches -/
namespace RingChord.Root
open Quartic75 Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {inner i : Bool} {F s z : ℝ}

private theorem local_branch (h : Root inner i F s z) :
    ContDiffAt ℝ 1 (uncurry (Z inner i)) (F,s) ∧
    ∀ᶠ fs in 𝓝 (F,s), Root inner i fs.1 fs.2 (Z inner i fs.1 fs.2) := by
  let p := (F,s)
  let f := fun x : (ℝ × ℝ) × ℝ =>
    C i*x.2+kAt x.1.1 x.2 - (C i-1+d i*x.1.2^2)
  have hf : ContDiffAt ℝ 1 f (p,z) := by
    have hk : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => kAt x.1.1 x.2) (p,z) :=
      (contDiffAt_const.mul (contDiffAt_fst.fst.sub (contDiffAt_snd.log h.pos.ne'))).exp
    exact ((contDiffAt_const.mul contDiffAt_snd).add hk).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,z) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p z)
    have hq := ((axis_slope i F h.pos).sub_const (C i-1+d i*s^2)).hasFDerivAt_equiv
      (div_ne_zero h.nonzero h.pos.ne')
    exact ⟨_,hq.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = z := hf.implicitFunction_apply_self pn hinv
  have hp : 0 < g p := by rw [eg]; exact h.pos
  let N := fun v : ℝ × ℝ => C i*g v-Chart.m*kAt v.1 (g v)
  have hc : ContinuousAt N p := by
    have hk : ContinuousAt (fun v : ℝ × ℝ => kAt v.1 (g v)) p :=
      (continuousAt_const.mul (continuousAt_fst.sub (hg.continuousAt.log hp.ne'))).rexp
    exact (continuousAt_const.mul hg.continuousAt).sub (continuousAt_const.mul hk)
  have hn : ∀ᶠ v in 𝓝 p, if inner then 0 < N v else N v < 0 := by
    have he : N p = C i*z-Chart.m*kAt F z := by unfold N; rw [eg]
    cases inner
    · exact hc.eventually (gt_mem_nhds (he.symm ▸ h.sign))
    · exact hc.eventually (lt_mem_nhds (he.symm ▸ h.sign))
  have hh : ∀ᶠ v in 𝓝 p, Root inner i v.1 v.2 (g v) := by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hp),hn,
      hf.eventually_apply_implicitFunction pn hinv] with v hv hn he
    refine ⟨hv,?_,hn⟩
    change C i*g v+kAt v.1 (g v) - (C i-1+d i*v.2^2) =
      C i*z+kAt F z - (C i-1+d i*s^2) at he
    rw [h.eqn,sub_self] at he
    exact sub_eq_zero.mp he
  refine ⟨hg.congr_of_eventuallyEq (hh.mono fun _ hv => hv.eq),?_⟩
  filter_upwards [hh] with v hv
  rw [hv.eq]
  exact hv

theorem smooth (h : Root inner i F s z) : ContDiffAt ℝ 1 (uncurry (Z inner i)) (F,s) :=
  (local_branch h).1

theorem eventually (h : Root inner i F s z) :
    ∀ᶠ fs in 𝓝 (F,s), Root inner i fs.1 fs.2 (Z inner i fs.1 fs.2) :=
  (local_branch h).2

theorem zF_der (h : Root inner i F s z) :
    HasDerivAt (fun f => Z inner i f s)
      (-(Chart.m*kAt F z)*z/(C i*z-Chart.m*kAt F z)) F := by
  let g := fun f => Z inner i f s
  have he : g F = z := h.eq
  have hg : DifferentiableAt ℝ g F :=
    (h.smooth.comp (f:=fun f => (f,s)) F (by fun_prop)).differentiableAt_one
  have hk := (((hasDerivAt_id' F).sub (hg.hasDerivAt.log (he.trans_ne h.pos.ne'))).const_mul Chart.m).exp
  have hc : ContinuousAt (fun f => (f,s)) F := by fun_prop
  have ha : (fun f => C i*g f+kAt f (g f)) =ᶠ[𝓝 F] (fun _ => C i-1+d i*s^2) :=
    (hc.eventually h.eventually).mono fun _ hx => hx.eqn
  have hz := ((hg.hasDerivAt.const_mul (C i)).add hk).unique
    ((hasDerivAt_const F (C i-1+d i*s^2)).congr_of_eventuallyEq ha)
  change C i*deriv g F+kAt F (g F)*(Chart.m*(1-deriv g F/g F)) = 0 at hz
  rw [he] at hz
  apply hg.hasDerivAt.congr_deriv
  apply (eq_div_iff h.nonzero).mpr
  field_simp [h.pos.ne'] at hz
  linarith only [hz]

#print axioms smooth
#print axioms zF_der
end
end RingChord.Root
