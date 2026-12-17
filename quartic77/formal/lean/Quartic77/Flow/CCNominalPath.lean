import Quartic77.Flow.CCNominalContacts

/-! # The oriented integral on a general cut central level -/

namespace Center77.Nominal
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (height psi df wallPsi wallU wallW wallU_deriv wallW_deriv)
open Cap77.Nominal (Curve)
open scoped Topology
set_option autoImplicit false
variable {i j k : ℝ}

theorem wall_cont {x : ℝ} (hq : 0 < Contact.Q x) (hk : 0 < Contact.K x) :
    ContinuousAt wallPsi x := by
  have hu := (wallU_deriv x).continuousAt
  have hw := (wallW_deriv x).continuousAt
  have hq' : ContinuousAt (fun y => Aux.Q (wallU y) (wallW y)) x := by unfold Aux.Q; fun_prop
  have hk' : ContinuousAt (fun y => Aux.K (wallU y) (wallW y)) x := by unfold Aux.K; fun_prop
  have hQ : Aux.Q (wallU x) (wallW x) ≠ 0 := hq.ne'
  have hK : Aux.K (wallU x) (wallW x) ≠ 0 := hk.ne'
  have hm := Chart.m_pos
  unfold wallPsi psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := positivity)

/-- The only domain restrictions are positivity of Q and K along
    the curve. Either orientation of the wall is allowed. -/
theorem wall_integral (p : Curve) (hij : i ≤ j)
    (h : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s)) :
    (∫ s in i..j, p.pull s) = ∫ x in p.x i..p.x j, wallPsi x := by
  have hc : ContinuousOn wallPsi (p.x '' uIcc i j) := by
    rw [uIcc_of_le hij]
    rintro _ ⟨s,hs,rfl⟩
    have hp := p.pos s
    rw [(h s hs).1,(h s hs).2] at hp
    exact (wall_cont hp.1 hp.2).continuousWithinAt
  have hd (s : ℝ) : ContinuousAt (deriv p.x) s :=
    ((p.x_smooth s).derivWithin (m := 0) (by simp)).continuousAt
  rw [← intervalIntegral.integral_comp_mul_deriv'
    (fun s _ => (p.x_smooth s).differentiableAt_one.hasDerivAt)
    (fun s _ => (hd s).continuousWithinAt) hc]
  simp only [intervalIntegral.integral_of_le hij, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change p.pull s = wallPsi (p.x s) * deriv p.x s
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

theorem curve_integral (p : Curve) {h : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (c : Contacts h (p.x j) (p.x i)) (hu : p.u k = p.u 0) (hw : p.w k = p.w 0)
    (h₁ : ∀ s ∈ Icc 0 i, height (p.u s) (p.w s) = Chart.T-h)
    (h₂ : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s))
    (h₃ : ∀ s ∈ Icc j k, height (p.u s) (p.w s) = Chart.T-h) :
    (∫ s in 0..k, -p.pull s) = test h := by
  have hp (s t : ℝ) : IntervalIntegrable p.pull volume s t :=
    p.pull_cont.intervalIntegrable _ _
  obtain ⟨ui,wi⟩ := h₂ i ⟨le_rfl,hij⟩
  obtain ⟨uj,wj⟩ := h₂ j ⟨hij,le_rfl⟩
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals
    (hp 0 i) (hp i k), ← intervalIntegral.integral_add_adjacent_intervals (hp i j) (hp j k),
    p.oval hi h₁,wall_integral p hij h₂,p.oval hjk h₃,hu,hw,ui,wi,uj,wj,c.test_eq,boundary,
    intervalIntegral.integral_symm (p.x j) (p.x i) (f := wallPsi)]
  ring

end
end Center77.Nominal
