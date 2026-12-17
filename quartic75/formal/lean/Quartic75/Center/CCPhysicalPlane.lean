import Quartic75.Center.CCData
import Quartic75.Flow.LMPhysicalPlane

/-! # The physical differential for the unscaled central energy deficit -/

namespace Center75.Physical
open Quartic75 Dynamics Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

export Cap75.Physical (field_from form form_cont physical_deriv segment_pos segment_neg)

def deficit (q : Plane) :=
  Chart.T + eps * Real.log eps - (Aux.fstar q.1 q.2 + eps * Real.log (Aux.L q.2))

theorem deficit_energy (q : Plane) (hl : Aux.L q.2 ≠ 0) :
    deficit q = Chart.T + eps * Real.log eps - Chart.energy (Aux.fromPlane q) := by
  rw [Chart.energy, Aux.energy, Aux.to_from _ hl, Real.log_abs]
  rfl

theorem deficit_form {p : ℝ → Plane} {s d : ℝ} {v : Plane}
    (hp : HasDerivAt p v s) (he : HasDerivAt (fun z => deficit (p z)) d s)
    (hl : Aux.L (p s).2 ≠ 0)
    (hq : Chart.Q (p s).1 (p s).2 ≠ 0) (hk : Chart.Kstar (p s).1 (p s).2 ≠ 0)
    (ht : Aux.thetaDen (p s).1 (p s).2 ≠ 0) :
    form (p s) v = -Aux.thetaDen (p s).1 (p s).2 *
      (d + rho * Aux.theta (p s).1 (p s).2 v.1 v.2) := by
  have hs : HasDerivAt (fun z => Cap75.Physical.deficit (p z)) (d/Cap75.a^2) s :=
    he.div_const _
  rw [Cap75.Physical.deficit_form hp hs hl hq hk ht, Cap75.rho, rho]
  have ha := Cap75.a_pos.ne'
  field_simp

def clear (q : Plane) := 1/1000 < Chart.Q q.1 q.2 ∧ 1/G^2 < Chart.Kstar q.1 q.2

theorem clear_near {q : ℝ → Plane} {s : ℝ} (hq : ContinuousAt q s) (hc : clear (q s)) :
    ∀ᶠ u in 𝓝 s, clear (q u) := by
  have hz : ContinuousAt (fun u => Chart.Q (q u).1 (q u).2) s := by
    unfold Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hk : ContinuousAt (fun u => Chart.Kstar (q u).1 (q u).2) s := by
    unfold Chart.Kstar Aux.Kstar Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  exact (hz.eventually (lt_mem_nhds hc.1)).and (hk.eventually (lt_mem_nhds hc.2))

theorem F_true (j : Bool) (X t : ℝ) (hc : clear (point j X t)) :
    F j true X t = Aux.fstar (point j X t).1 (point j X t).2 := by
  change Real.log (max (1/1000) (Chart.Q _ _)) + Real.log (max (1/G^2) (Chart.Kstar _ _)) /
    Chart.m = Real.log (Chart.Q _ _) + (Data.nu:ℝ) * Real.log |Chart.Kstar _ _|
  rw [max_eq_right hc.1.le, max_eq_right hc.2.le, Real.log_abs]
  simp only [Data.nu, Chart.m, Rat.cast_div, Rat.cast_one]
  ring

theorem sgn_ne (j : Bool) : sgn j ≠ 0 := by cases j <;> norm_num [sgn]

theorem L_value (j : Bool) (X t : ℝ) : Aux.L (point j X t).2 = sgn j*t := by
  unfold point Aux.L
  ring

theorem L_abs (j : Bool) (X t : ℝ) (ht : 0 ≤ t) : |Aux.L (point j X t).2| = t := by
  rw [L_value, abs_mul, abs_of_nonneg ht]
  cases j <;> simp [sgn]

#print axioms deficit_form

end
end Center75.Physical
