import Quartic75.Exterior.EPNominalData

/-! # Integrating signed walls and level arcs of a peak -/

noncomputable section
namespace Peak75.Nominal
open Quartic75 Dyadic Set Filter MeasureTheory
open Dyadic.ChordForm (psi df wallU wallW wallPsi wallU_deriv wallW_deriv)
open scoped Topology
set_option autoImplicit false

/-- Abscissa, rotated coordinates and regularity along a peak. -/
structure Curve where
  x : ℝ → ℝ
  u : ℝ → ℝ
  w : ℝ → ℝ
  x_smooth : ∀ s, ContDiffAt ℝ 1 x s
  u_smooth : ∀ s, ContDiffAt ℝ 1 u s
  w_smooth : ∀ s, ContDiffAt ℝ 1 w s
  pos : ∀ s, 0 < Aux.Q (u s) (w s) ∧ Aux.K (u s) (w s) < 0

def Curve.z (p : Curve) (s : ℝ) := Aux.Q (p.u s) (p.w s)
def Curve.pull (p : Curve) (s : ℝ) :=
  psi (p.x s) (p.u s) (p.w s) (deriv p.u s) (deriv p.w s)

private theorem deriv_cont {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x :=
  (hf.derivWithin (m := 0) (by simp)).continuousAt

theorem Curve.z_smooth (p : Curve) (s : ℝ) : ContDiffAt ℝ 1 p.z s :=
  (contDiffAt_const.sub ((p.u_smooth s).pow 2)).sub ((p.w_smooth s).pow 2)

theorem Curve.pull_cont (p : Curve) : Continuous p.pull := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hx := (p.x_smooth s).continuousAt
  have hu := (p.u_smooth s).continuousAt
  have hw := (p.w_smooth s).continuousAt
  have hi := deriv_cont (p.u_smooth s)
  have hj := deriv_cont (p.w_smooth s)
  obtain ⟨hq,hk⟩ := p.pos s
  have hm := Chart.m_pos
  have hq' : ContinuousAt (fun x => Aux.Q (p.u x) (p.w x)) s :=
    (p.z_smooth s).continuousAt
  have hk' : ContinuousAt (fun x => Aux.K (p.u x) (p.w x)) s := by
    unfold Aux.K
    fun_prop
  have he := hk.ne
  unfold Curve.pull psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := first | positivity | assumption | exact mul_ne_zero hq.ne' he)

variable {v l r i j : ℝ}

/-- A change of variable on the closed interval, with the pullback
    identity required only in its interior. -/
private theorem subst {F q G : ℝ → ℝ} (hij : i ≤ j)
    (hq : ∀ s, ContDiffAt ℝ 1 q s) (hc : ∀ s ∈ Icc i j, ContinuousAt G (q s))
    (he : ∀ s ∈ Ioo i j, F s = G (q s) * deriv q s) :
    (∫ s in i..j, F s) = (∫ z in q i..q j, G z) ∧
      IntervalIntegrable G volume (q i) (q j) := by
  have hg : ContinuousOn G (q '' uIcc i j) := by
    rw [uIcc_of_le hij]
    rintro _ ⟨s,hs,rfl⟩
    exact (hc s hs).continuousWithinAt
  refine ⟨?_, (hg.mono (intermediate_value_uIcc
    (fun s _ => (hq s).continuousAt.continuousWithinAt))).intervalIntegrable⟩
  rw [← intervalIntegral.integral_comp_mul_deriv'
    (fun s _ => (hq s).differentiableAt_one.hasDerivAt)
    (fun s _ => (deriv_cont (hq s)).continuousWithinAt) hg]
  simp only [intervalIntegral.integral_of_le hij, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo he

private theorem wall_cont {s : ℝ} (hq : 0 < Q s) (hk : Kcut s < 0) : ContinuousAt wallPsi s := by
  have hu := (wallU_deriv s).continuousAt
  have hw := (wallW_deriv s).continuousAt
  have hz : ContinuousAt (fun x => Aux.Q (wallU x) (wallW x)) s := by unfold Aux.Q; fun_prop
  have ht : ContinuousAt (fun x => Aux.K (wallU x) (wallW x)) s := by unfold Aux.K; fun_prop
  have hq' : Aux.Q (wallU s) (wallW s) ≠ 0 := hq.ne'
  have hk' : Aux.K (wallU s) (wallW s) ≠ 0 := hk.ne
  have he := mul_ne_zero hq' hk'
  unfold wallPsi psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := assumption)

/-- Integration along an arbitrary parametrized piece of the wall. -/
theorem Curve.wall (p : Curve) (hij : i ≤ j)
    (h : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s)) :
    (∫ s in i..j, p.pull s) = ∫ x in p.x i..p.x j, wallPsi x := by
  have hc (s : ℝ) (hs : s ∈ Icc i j) : ContinuousAt wallPsi (p.x s) := by
    have hp := p.pos s
    rw [(h s hs).1,(h s hs).2] at hp
    exact wall_cont hp.1 hp.2
  apply And.left (subst hij p.x_smooth hc ?_)
  intro s hs
  obtain ⟨hu,hw⟩ := h s (Ioo_subset_Icc_self hs)
  have hn : ∀ᶠ t in 𝓝 s, t ∈ Icc i j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  have hu' := ((wallU_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.u =ᶠ[𝓝 s] wallU ∘ p.x from hn.mono (fun t ht => (h t ht).1))
  have hw' := ((wallW_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.w =ᶠ[𝓝 s] wallW ∘ p.x from hn.mono (fun t ht => (h t ht).2))
  unfold Curve.pull wallPsi
  rw [hu,hw,hu'.deriv,hw'.deriv]
  unfold psi df Aux.omega Aux.dQ Aux.dK
  ring

end Peak75.Nominal
end

