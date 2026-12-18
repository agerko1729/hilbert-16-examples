import Quartic77.Full.FOForm
import Quartic77.Model.Leibniz
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Extending Full77.FOPrim across the contact.

# The half-turn primitive of an antiperiodic differential -/
namespace Full77.Touch
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

private def tube := {v : ℝ×ℝ | v.2 ∈ band}
private theorem tube_open : IsOpen tube := isOpen_Ioo.preimage continuous_snd

variable {f : ℝ → ℝ → ℝ} {h : ℝ}

def COne (f : ℝ → ℝ → ℝ) := ∀ t h, h ∈ band → ContDiffAt ℝ 1 (uncurry f) (t,h)

theorem COne.cont (hf : COne f) (hh : h ∈ band) : Continuous (fun t => f t h) :=
  continuous_iff_continuousAt.mpr (fun t => (d1_has (hf t h hh).differentiableAt_one).continuousAt)

theorem COne.vert (hf : COne f) (t : ℝ) (hh : h ∈ band) : ContinuousAt (uncurry (d2 f)) (t,h) := by
  have hv : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (0,1)) (t,h) :=
    ((hf t h hh).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hv.congr_of_eventuallyEq
  filter_upwards [tube_open.mem_nhds (show (t,h) ∈ tube from hh)] with p hp
  exact d2_eq (hf _ _ hp).differentiableAt_one

theorem prim_half (hf : ∀ t, f (t+Real.pi) h = -f t h) (t : ℝ) :
    prim f (t+Real.pi) h = -prim f t h := by
  unfold prim
  rw [← intervalIntegral.integral_comp_add_right (fun s => f s h) Real.pi]
  simp_rw [hf]
  rw [intervalIntegral.integral_neg]
  ring

private theorem prim_hor (hf : Continuous (fun s => f s h)) (t : ℝ) :
    HasDerivAt (fun s => prim f s h) ((f t h-f (t+Real.pi) h)/2) t := by
  let g := fun t => ∫ s in (0:ℝ)..t, f s h
  have hg (s : ℝ) : HasDerivAt g (f s h) s := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : (fun s => prim f s h) = fun s => (g s-g (s+Real.pi))/2 := by
    funext s
    dsimp only [prim,g]
    rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s)
      (hf.intervalIntegrable s (s+Real.pi))]
    ring
  rw [he]
  simpa only [mul_one] using
    ((hg t).sub ((hg (t+Real.pi)).comp t ((hasDerivAt_id' t).add_const Real.pi))).div_const 2

theorem prim_der (hf : COne f) (t : ℝ) (hh : h ∈ band) (ha : f (t+Real.pi) h = -f t h) :
    HasDerivAt (fun s => prim f s h) (f t h) t := by
  apply (prim_hor (hf.cont hh) t).congr_deriv
  rw [ha]
  ring

private theorem prim_vert (hf : COne f) (t : ℝ) (hh : h ∈ band) :
    HasDerivAt (prim f t) (prim (d2 f) t h) h := by
  have he : ∀ᶠ z in 𝓝 h, Quartic77.Leibniz.Regular (fun _ => t) (fun _ => t+Real.pi)
      (fun z s => f s z) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with z hz
    refine ⟨contDiffAt_const,contDiffAt_const,le_add_of_nonneg_right Real.pi_pos.le,fun s _ => ?_⟩
    exact (hf s z hz).comp (f:=fun p : ℝ×ℝ => (p.2,p.1)) (z,s) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := (Quartic77.Leibniz.hasDerivAt he).neg.div_const 2
  simp only [deriv_const,zero_mul,sub_zero,zero_add] at hd
  exact hd

theorem prim_d2 (hf : COne f) (t : ℝ) (hh : h ∈ band) :
    d2 (prim f) t h = prim (d2 f) t h := (prim_vert hf t hh).deriv

private theorem prim_cont (hf : ∀ t h, h ∈ band → ContinuousAt (uncurry f) (t,h)) :
    ContinuousOn (uncurry (prim f)) tube := by
  rw [continuousOn_iff_continuous_restrict]
  let g := fun (v : tube) (s : ℝ) => f (s+v.val.1) v.val.2
  have hc : Continuous (uncurry g) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨v,s⟩
    have hm : Continuous (fun p : tube × ℝ => (p.2+p.1.val.1,p.1.val.2)) := by fun_prop
    exact (hf (s+v.val.1) v.val.2 v.property).comp_of_eq hm.continuousAt rfl
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc 0 Real.pi
  apply (hi.neg.div_const 2).congr
  intro v
  change -(∫ s in (0:ℝ)..Real.pi, f (s+v.val.1) v.val.2)/2 = prim f v.val.1 v.val.2
  rw [intervalIntegral.integral_comp_add_right (fun s => f s v.val.2),zero_add,add_comm Real.pi]
  rfl

theorem prim_smooth (hf : COne f) (t : ℝ) (hh : h ∈ band) :
    ContDiffAt ℝ 1 (uncurry (prim f)) (t,h) := by
  let c := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  let a := fun s x => c ((f s x-f (s+Real.pi) x)/2)
  let b := fun s x => c (prim (d2 f) s x)
  have ca (v : ℝ×ℝ) (hv : v ∈ tube) : ContinuousAt (uncurry a) v := by
    have hm : Continuous (fun p : ℝ×ℝ => (p.1+Real.pi,p.2)) := by fun_prop
    have hs := ((hf (v.1+Real.pi) v.2 hv).continuousAt.comp_of_eq hm.continuousAt rfl)
    exact c.continuous.continuousAt.comp (((hf _ _ hv).continuousAt.sub hs).div_const _)
  have cb (v : ℝ×ℝ) (hv : v ∈ tube) : ContinuousAt (uncurry b) v :=
    c.continuous.continuousAt.comp ((prim_cont (fun s _ h => hf.vert s h)).continuousAt (tube_open.mem_nhds hv))
  rw [contDiffAt_one_iff]
  refine ⟨fun v => (uncurry a v).coprod (uncurry b v),tube,tube_open.mem_nhds hh,
    fun v hv => ((ca v hv).continuousLinearMapCoprod (cb v hv)).continuousWithinAt,?_⟩
  intro v hv
  apply HasStrictFDerivAt.hasFDerivAt
  refine hasStrictFDerivAt_uncurry_coprod (f:=prim f) (u:=v) (f₁:=a) (f₂:=b) ?_ ?_ (ca v hv) (cb v hv)
  · filter_upwards [tube_open.mem_nhds hv] with w hw
    exact (prim_hor (hf.cont hw) _).hasFDerivAt
  · filter_upwards [tube_open.mem_nhds hv] with w hw
    exact (prim_vert hf _ hw).hasFDerivAt

end
end Full77.Touch
