import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-!
# Holomorphic dependence on the short-chord parameter

No holomorphic extension off the real segment of a uniform size
is assumed. Joint analyticity near each point of the segment
gives a continuous parameter derivative, bounded on each smaller
closed disk times the segment.
-/
namespace Dyadic.Holomorphic

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Interval Topology
set_option autoImplicit false

def scaled (g : ℂ × ℂ → ℂ) (v : ℂ) :=
  v * ∫ x in (-1:ℝ)..1, g (v,(x:ℂ))

private def vDeriv (g : ℂ × ℂ → ℂ) (p : ℂ × ℝ) :=
  fderiv ℂ g (p.1,(p.2:ℂ)) (1,0)

private lemma vDeriv_cont {g : ℂ × ℂ → ℂ} {p : ℂ × ℝ}
    (h : AnalyticAt ℂ g (p.1,(p.2:ℂ))) : ContinuousAt (vDeriv g) p := by
  have hf : ContinuousAt (fun t : ℂ × ℝ => (t.1,(t.2:ℂ))) p := by fun_prop
  have hg := h.fderiv.continuousAt.comp (f := fun t : ℂ × ℝ => (t.1,(t.2:ℂ))) hf
  exact hg.clm_apply continuousAt_const

private lemma param_deriv {g : ℂ × ℂ → ℂ} {z : ℂ} {x : ℝ}
    (h : AnalyticAt ℂ g (z,(x:ℂ))) :
    HasDerivAt (fun v : ℂ => g (v,(x:ℂ))) (vDeriv g (z,x)) z := by
  have hp : HasDerivAt (fun v : ℂ => (v,(x:ℂ))) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z (x:ℂ))
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt z hp

private lemma integral_diff {g : ℂ × ℂ → ℂ} {R : ℝ}
    (ha : ∀ v : ℂ, ‖v‖ < R → ∀ x : ℝ, |x| ≤ 1 → AnalyticAt ℂ g (v,(x:ℂ))) :
    DifferentiableOn ℂ (fun v : ℂ => ∫ x in (-1:ℝ)..1, g (v,(x:ℂ))) (ball 0 R) := by
  intro v hv
  rw [mem_ball_zero_iff] at hv
  let r := (‖v‖+R)/2
  have vr : ‖v‖ < r := by dsimp [r]; linarith
  have rr : r < R := by dsimp [r]; linarith
  let s := closedBall (0:ℂ) r
  have hs : s ∈ 𝓝 v :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr vr)) ball_subset_closedBall
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have ha' (w : ℂ) (hw : w ∈ s) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :=
    ha w ((mem_closedBall_zero_iff.mp hw).trans_lt rr) x (abs_le.mpr hx)
  let G := fun (w : ℂ) (x : ℝ) => g (w,(x:ℂ))
  let G' := fun (w : ℂ) (x : ℝ) => vDeriv g (w,x)
  have hcont (w : ℂ) (hw : w ∈ s) : ContinuousOn (G w) (Icc (-1:ℝ) 1) := by
    intro x hx
    have ht : ContinuousAt (fun y : ℝ => (w,(y:ℂ))) x := by fun_prop
    exact ((ha' w hw x hx).continuousAt.comp (f := fun y : ℝ => (w,(y:ℂ))) ht).continuousWithinAt
  have hv' : v ∈ s := mem_closedBall_zero_iff.mpr vr.le
  have hdcont : ContinuousOn (G' v) (Icc (-1:ℝ) 1) := by
    intro x hx
    have ht : ContinuousAt (fun y : ℝ => (v,y)) x := by fun_prop
    exact ((vDeriv_cont (p := (v,x)) (ha' v hv' x hx)).comp ht).continuousWithinAt
  have hcompact : IsCompact (s ×ˢ Icc (-1:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont' : ContinuousOn (vDeriv g) (s ×ˢ Icc (-1:ℝ) 1) := by
    intro p hp
    exact (vDeriv_cont (ha' p.1 hp.1 p.2 hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hcont'
  have hm : ∀ᶠ w in 𝓝 v, AEStronglyMeasurable (G w) (volume.restrict (Ι (-1:ℝ) 1)) := by
    filter_upwards [hs] with w hw
    exact (intervalIntegrable_iff.mp ((hcont w hw).intervalIntegrable_of_Icc hab)).1
  have hmd : AEStronglyMeasurable (G' v) (volume.restrict (Ι (-1:ℝ) 1)) :=
    (intervalIntegrable_iff.mp (hdcont.intervalIntegrable_of_Icc hab)).1
  have hb : ∀ᵐ x ∂volume, x ∈ Ι (-1:ℝ) 1 → ∀ w ∈ s, ‖G' w x‖ ≤ C := by
    filter_upwards [] with x hx w hw
    rw [uIoc_of_le hab] at hx
    exact hC (w,x) ⟨hw,hx.1.le,hx.2⟩
  have hd : ∀ᵐ x ∂volume, x ∈ Ι (-1:ℝ) 1 → ∀ w ∈ s,
      HasDerivAt (fun z => G z x) (G' w x) w := by
    filter_upwards [] with x hx w hw
    rw [uIoc_of_le hab] at hx
    exact param_deriv (ha' w hw x ⟨hx.1.le,hx.2⟩)
  have A := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (bound := fun _ => C)
    hs hm ((hcont v hv').intervalIntegrable_of_Icc hab) hmd hb intervalIntegrable_const hd
  exact A.2.differentiableAt.differentiableWithinAt

theorem scaled_analytic {g : ℂ × ℂ → ℂ} {R : ℝ}
    (ha : ∀ v : ℂ, ‖v‖ < R → ∀ x : ℝ, |x| ≤ 1 → AnalyticAt ℂ g (v,(x:ℂ)))
    {v : ℂ} (hv : ‖v‖ < R) : AnalyticAt ℂ (scaled g) v := by
  have h := (integral_diff ha).analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv))
  exact analyticAt_id.mul h

theorem scaled_bound {g : ℂ × ℂ → ℂ} {B : ℝ} {v : ℂ}
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖g (v,(x:ℂ))‖ ≤ B) :
    ‖scaled g v‖ ≤ ‖v‖ * (2*B) := by
  rw [scaled, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
  calc
    _ ≤ B * |(1:ℝ)-(-1)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le (by norm_num)] at hx
      exact hb x (abs_le.mpr ⟨hx.1.le,hx.2⟩)
    _ = _ := by norm_num; ring

theorem scaled_real {g : ℂ × ℂ → ℂ} {v : ℝ} {f : ℝ → ℝ}
    (he : ∀ x : ℝ, |x| ≤ 1 → g ((v:ℂ),(x:ℂ)) = ↑(f (v*x))) :
    scaled g v = ↑(∫ r in -v..v, f r) := by
  have h : (∫ x in (-1:ℝ)..1, g ((v:ℂ),(x:ℂ))) =
      (∫ x in (-1:ℝ)..1, (f (v*x) : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact he x (abs_le.mpr hx)
  rw [scaled, h, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
  congr 1
  have e := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := (1:ℝ)) f v
  rw [show v * (-1:ℝ) = -v by ring, show v * (1:ℝ) = v by ring, smul_eq_mul] at e
  exact e


end
end Dyadic.Holomorphic
