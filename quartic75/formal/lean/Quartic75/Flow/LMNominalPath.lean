import Quartic75.Tangency.DYForm

/-!
# Integrating along a parametrized lower cap

The three pieces run from a base point on the arc to the right contact,
along the wall to the left contact, and back to the base point.
On each arc we substitute Q for the parameter. The substitution needs
no bound on the inverse speed, even at the contacts.
-/

noncomputable section
namespace Cap75.Nominal
open Quartic75 Dyadic Dyadic.ChordForm Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

/-- Abscissa, rotated coordinates and regularity along a cap. -/
structure Curve where
  x : ℝ → ℝ
  u : ℝ → ℝ
  w : ℝ → ℝ
  x_smooth : ∀ s, ContDiffAt ℝ 1 x s
  u_smooth : ∀ s, ContDiffAt ℝ 1 u s
  w_smooth : ∀ s, ContDiffAt ℝ 1 w s
  pos : ∀ s, 0 < Aux.Q (u s) (w s) ∧ 0 < Aux.K (u s) (w s)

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
  unfold Curve.pull psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := positivity)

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

/-- Integration along an arbitrary parametrized piece of the wall. -/
theorem Curve.wall (p : Curve) (hij : i ≤ j)
    (h : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s) ∧
      p.x s ∈ Icc 0 (1/100)) :
    (∫ s in i..j, p.pull s) = ∫ x in p.x i..p.x j, wallPsi x := by
  apply And.left (subst hij p.x_smooth
    (fun s hs => (wall_cont (v := 0) (h s hs).2.2).1) ?_)
  intro s hs
  obtain ⟨hu,hw,_⟩ := h s (Ioo_subset_Icc_self hs)
  have hn : ∀ᶠ t in 𝓝 s, t ∈ Icc i j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  have hu' := ((wallU_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.u =ᶠ[𝓝 s] wallU ∘ p.x from hn.mono (fun t ht => (h t ht).1))
  have hw' := ((wallW_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.w =ᶠ[𝓝 s] wallW ∘ p.x from hn.mono (fun t ht => (h t ht).2.1))
  unfold Curve.pull wallPsi
  rw [hu,hw,hu'.deriv,hw'.deriv]
  unfold psi df Aux.omega Aux.dQ Aux.dK
  ring

private theorem arc_cont {U W : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 1 U x) (hw : ContDiffAt ℝ 1 W x)
    (hq : 0 < Aux.Q (U x) (W x)) (hk : 0 < Aux.K (U x) (W x)) :
    ContinuousAt (arcPsi U W) x := by
  have hu' := hu.continuousAt
  have hw' := hw.continuousAt
  have hi := deriv_cont hu
  have hj := deriv_cont hw
  have hq' : ContinuousAt (fun y => Aux.Q (U y) (W y)) x := by unfold Aux.Q; fun_prop
  have hk' : ContinuousAt (fun y => Aux.K (U y) (W y)) x := by unfold Aux.K; fun_prop
  unfold arcPsi Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK
  fun_prop (disch := positivity)

theorem Curve.arc (p : Curve) (hij : i ≤ j) (c : Contacts v l r)
    (h : ∀ s ∈ Icc i j, height (p.u s) (p.w s) = Chord.energy Chart.T v ∧
      cut (p.u s) (p.w s) ≤ 0) :
    (∫ s in i..j, p.pull s) = (∫ z in p.z i..p.z j, arcPsi (zU v) (zW v) z) ∧
    IntervalIntegrable (arcPsi (zU v) (zW v)) volume (p.z i) (p.z j) := by
  have rep (s : ℝ) (hs : s ∈ Icc i j) :
      p.u s = zU v (p.z s) ∧ p.w s = zW v (p.z s) ∧
        ContDiffAt ℝ 1 (zU v) (p.z s) ∧ ContDiffAt ℝ 1 (zW v) (p.z s) := by
    obtain ⟨y,⟨hy,hu,hw⟩,_⟩ := c.covers (p.pos s) (h s hs).1 (h s hs).2
    have he : p.z s = Contact.Q y := by
      unfold Curve.z
      rw [← hu,← hw,(c.arc_conics hy).1]
    rw [he]
    exact ⟨hu.symm,hw.symm,c.z_smooth hy⟩
  refine subst hij p.z_smooth ?_ ?_
  · intro s hs
    obtain ⟨hu,hw,hU,hW⟩ := rep s hs
    have hp := p.pos s
    rw [hu,hw] at hp
    exact arc_cont hU hW hp.1 hp.2
  · intro s hs
    obtain ⟨hu,hw,hU,hW⟩ := rep s (Ioo_subset_Icc_self hs)
    have hn : ∀ᶠ t in 𝓝 s, t ∈ Icc i j :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
    have hf : (fun t => height (p.u t) (p.w t)) =ᶠ[𝓝 s] fun _ => Chord.energy Chart.T v :=
      hn.mono (fun t ht => (h t ht).1)
    have hd := (height_deriv (p.u_smooth s).differentiableAt_one.hasDerivAt
      (p.w_smooth s).differentiableAt_one.hasDerivAt (p.pos s).1.ne' (p.pos s).2.ne').unique
        ((hasDerivAt_const s _).congr_of_eventuallyEq hf)
    have hz := (p.z_smooth s).differentiableAt_one.hasDerivAt
    have du := (hU.differentiableAt_one.hasDerivAt.comp s hz).congr_of_eventuallyEq
      (show p.u =ᶠ[𝓝 s] zU v ∘ p.z from hn.mono (fun t ht => (rep t ht).1))
    have dw := (hW.differentiableAt_one.hasDerivAt.comp s hz).congr_of_eventuallyEq
      (show p.w =ᶠ[𝓝 s] zW v ∘ p.z from hn.mono (fun t ht => (rep t ht).2.1))
    unfold Curve.pull psi arcPsi
    rw [hd,mul_zero,sub_zero,du.deriv,dw.deriv,hu,hw]
    unfold Aux.omega Aux.dQ Aux.dK
    ring

theorem Curve.integral (p : Curve) {k : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hv : 0 < v) (hv' : v ≤ 3/1000) (c : Contacts v (p.x j) (p.x i))
    (he : p.z k = p.z 0)
    (h₁ : ∀ s ∈ Icc 0 i, height (p.u s) (p.w s) = Chord.energy Chart.T v ∧
      cut (p.u s) (p.w s) ≤ 0)
    (h₂ : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s) ∧
      p.x s ∈ Icc 0 (1/100))
    (h₃ : ∀ s ∈ Icc j k, height (p.u s) (p.w s) = Chord.energy Chart.T v ∧
      cut (p.u s) (p.w s) ≤ 0) :
    (∫ s in 0..k, -p.pull s) = chord v := by
  obtain ⟨e₁,m₁⟩ := p.arc hi c h₁
  have e₂ := p.wall hij h₂
  obtain ⟨e₃,m₃⟩ := p.arc hjk c h₃
  rw [he] at e₃ m₃
  have hsum := intervalIntegral.integral_add_adjacent_intervals m₃ m₁
  have hz (s) (hs : s ∈ Icc i j) : p.z s = Contact.Q (p.x s) := by
    unfold Curve.z
    rw [(h₂ s hs).1,(h₂ s hs).2.1]
    rfl
  have hp (s t : ℝ) : IntervalIntegrable p.pull volume s t :=
    p.pull_cont.intervalIntegrable _ _
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals
    (hp 0 i) (hp i k), ← intervalIntegral.integral_add_adjacent_intervals (hp i j) (hp j k),
    e₁,e₂,e₃, chord_eq_contour hv hv' c, contour, ← hz i ⟨le_rfl,hij⟩,
    ← hz j ⟨hij,le_rfl⟩]
  rw [intervalIntegral.integral_symm (p.x i) (p.x j),
      intervalIntegral.integral_symm (p.z j) (p.z i)]
  linarith only [hsum]

#print axioms Curve.integral
end Cap75.Nominal

