import Quartic75.Exterior.EANominalPass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The two wall intervals close the outer and inner arcs -/
namespace Annular75.Nominal.Graph
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ} (G : Graph j h)

private theorem periodic_deriv {f : ℝ → ℝ} (hp : Periodic f (2*π))
    (hf : ∀ s, DifferentiableAt ℝ f s) : Periodic (deriv f) (2*π) := by
  intro s
  have hd := (hf (s+2*π)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const (2*π))
  have hh : f =ᶠ[𝓝 s] (fun t => f (t+2*π)) := Filter.Eventually.of_forall (fun t => (hp t).symm)
  simpa only [mul_one] using (hd.congr_of_eventuallyEq hh).deriv.symm

theorem period_pull : Periodic (fun s => -G.curve.pull s) (2*π) := by
  have hu : Periodic G.curve.u (2*π) := by intro s; simp only [curve,G.x_period,G.t_period]
  have hw : Periodic G.curve.w (2*π) := by intro s; simp only [curve,G.x_period,G.t_period]
  have hdu := periodic_deriv hu (fun s => (G.curve.u_smooth s).differentiableAt_one)
  have hdw := periodic_deriv hw (fun s => (G.curve.w_smooth s).differentiableAt_one)
  have hx : Periodic G.curve.x (2*π) := G.x_period
  intro s
  simp only [Peak75.Nominal.Curve.pull,hx s,hu s,hw s,hdu s,hdw s]

theorem integral : (∫ s in 0..2*π, -G.curve.pull s) = test j h := by
  obtain ⟨s,t,u,v,H⟩ := G.slices
  have hint (a b : ℝ) : IntervalIntegrable (fun s => -G.curve.pull s) volume a b :=
    G.curve.pull_cont.neg.intervalIntegrable _ _
  have he := G.period_pull.intervalIntegral_add_eq 0 s
  rw [zero_add] at he
  rw [he,← intervalIntegral.integral_add_adjacent_intervals (hint s t) (hint t (s+2*π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint t u) (hint u (s+2*π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u v) (hint v (s+2*π)),
    G.wall H.st.le H.left,G.wall H.uv.le H.right]
  have hs : G.t (s+2*π) = -d := (G.t_period s).trans (H.left s ⟨le_rfl,H.st.le⟩)
  have hi := G.pass H.tu.le H.inner (H.left t ⟨H.st.le,le_rfl⟩) (H.right u ⟨le_rfl,H.uv.le⟩) H.enter H.exit
  have ho := G.pass (r:=!j) (by linarith only [H.top,H.pos]) H.outer
    (H.right v ⟨H.uv.le,le_rfl⟩) hs (by simpa using H.stop) (by rw [G.x_period]; exact H.start)
  rw [G.x_period] at ho
  cases j <;> simp only [Bool.not_false,Bool.not_true,sgn,Bool.false_eq_true,if_false,if_true,
    test,RingChord.test] at hi ho ⊢ <;> linarith only [hi,ho]

#print axioms integral
end
end Annular75.Nominal.Graph

