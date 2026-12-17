import Quartic75.Medium.LNPhysicalTime
import Quartic75.Medium.LNData
import Quartic75.Medium.LNFormBase

/-! # Physical velocity and the determinant in the auxiliary chart -/

namespace Mid75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false

theorem field_from (q : Plane) (hl : Aux.L q.2 ≠ 0) :
    field (Aux.fromPlane q) =
      ((1/Aux.L q.2)^4 * (-q.1 * Aux.alphaX q.1 q.2 - Aux.L q.2 * Aux.alphaY q.1 q.2),
       (1/Aux.L q.2)^4 * (-Aux.alphaX q.1 q.2)) := by
  have he := Aux.to_from q hl
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [Aux.toPlane,Aux.fromPlane] at hx hy
  rw [Aux.fromPlane, field_projective _ _ (one_div_ne_zero hl)]
  simp only [hx,hy]

def form (q d : Plane) := Aux.alpha q.1 q.2 d.1 d.2

theorem form_cont {q d : ℝ → Plane} {s : ℝ} (hq : ContinuousAt q s) (hd : ContinuousAt d s)
    (hL : Aux.L (q s).2 ≠ 0) : ContinuousAt (fun z => form (q z) (d z)) s := by
  rw [Aux.L] at hL
  dsimp only [form, Aux.alpha, Aux.dQ, Aux.dKstar, Aux.omegaStar, Aux.omega, Aux.A1, Aux.A2,
    Aux.correction, Aux.shift, Aux.dK, Aux.Kstar, Aux.Q, Aux.K, Aux.U, Aux.W, Aux.L, Aux.T, Aux.b]
  fun_prop (disch := assumption)

private theorem kernel_wedge (q d v : Plane) (hz : form q v = 0) :
    form q d * v.1 = -wedge d v * Aux.alphaY q.1 q.2 ∧
    form q d * v.2 = wedge d v * Aux.alphaX q.1 q.2 := by
  rw [form, Aux.alpha_linear] at hz ⊢
  unfold wedge
  constructor
  · linear_combination d.1*hz
  · linear_combination d.2*hz

/-- Here d is any transverse direction. The squared factor of L
is essential when the field is evaluated in physical time. -/
theorem physical_deriv {p : ℝ → Plane} {s : ℝ} {v d : Plane}
    (hp : HasDerivAt p v s) (hl : Aux.L (p s).2 ≠ 0) (hd : form (p s) d ≠ 0)
    (hk : form (p s) v = 0) :
    HasDerivAt (fun u => Aux.fromPlane (p u))
      ((Aux.L (p s).2 ^ 2 * wedge d v / form (p s) d) • field (Aux.fromPlane (p s))) s := by
  have hx : HasDerivAt (fun u => (p u).1) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hy : HasDerivAt (fun u => (p u).2) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hL : HasDerivAt (fun u => Aux.L (p u).2) v.2 s := hy.add_const _
  obtain ⟨hu,hw⟩ := kernel_wedge (p s) d v hk
  apply ((hx.div hL hl).prodMk ((hasDerivAt_const s (1:ℝ)).div hL hl)).congr_deriv
  rw [field_from _ hl]
  ext <;> dsimp
  · field_simp
    linear_combination Aux.L (p s).2*hu - (p s).1*hw
  · field_simp
    linear_combination -hw

/-- The deficit records the energy in lower-cap units. -/
def deficit (q : Plane) :=
  (Chart.T + eps * Real.log eps - (Aux.fstar q.1 q.2 + eps * Real.log (Aux.L q.2))) / a^2

theorem deficit_energy (q : Plane) (hl : Aux.L q.2 ≠ 0) :
    deficit q = (Chart.T + eps * Real.log eps - Aux.energy (Aux.fromPlane q)) / a^2 := by
  rw [Aux.energy, Aux.to_from _ hl, Real.log_abs]
  rfl

theorem deficit_form {p : ℝ → Plane} {s d : ℝ} {v : Plane}
    (hp : HasDerivAt p v s) (he : HasDerivAt (fun z => deficit (p z)) d s)
    (hl : Aux.L (p s).2 ≠ 0)
    (hq : Chart.Q (p s).1 (p s).2 ≠ 0) (hk : Chart.Kstar (p s).1 (p s).2 ≠ 0)
    (ht : Aux.thetaDen (p s).1 (p s).2 ≠ 0) :
    form (p s) v = -a^2 * Aux.thetaDen (p s).1 (p s).2 *
      (d + rho * Aux.theta (p s).1 (p s).2 v.1 v.2) := by
  have hx : HasDerivAt (fun u => (p u).1) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hy : HasDerivAt (fun u => (p u).2) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hL : HasDerivAt (fun u => Aux.L (p u).2) v.2 s := hy.add_const _
  have hf := (Aux.fstar_derivative hx hy hq hk).add ((hL.log hl).const_mul eps)
  have h := he.unique ((hf.const_sub (Chart.T + eps * Real.log eps)).div_const (a^2))
  rw [form, alpha_eq _ _ _ _ hq hk ht, h, rho]
  change _ * (_ + eps * _ - sigma * _) = _
  have ha := a_pos.ne'
  field_simp
  ring

#print axioms physical_deriv
#print axioms deficit_form

end
end Mid75.Physical
