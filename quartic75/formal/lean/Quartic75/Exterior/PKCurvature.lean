import Quartic75.Exterior.PKLabel
import Quartic75.Exterior.PKContactOpen
import Quartic75.Exterior.PKReduction

/-! # Curvature of the sum of the wall and two arc terms -/
namespace PKChord
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def Controlled (f : ℝ → ℝ) : Prop := ∀ l, Good l →
  DifferentiableAt ℝ f l ∧ DifferentiableAt ℝ (deriv f) l ∧ |deriv (deriv f) l| ≤ 10^34

private theorem add_bound {f g u : ℝ → ℝ} (hg : Controlled g) (hu : Controlled u)
    (he : ∀ l, Good l → f l = g l + u l) {l : ℝ} (ht : Good l) :
    DifferentiableAt ℝ (deriv f) l ∧ |deriv (deriv f) l| ≤ 10^35 := by
  have hp (x : ℝ) (hx : Good x) : deriv f x = deriv g x + deriv u x := by
    have hi : f =ᶠ[𝓝 x] (fun y => g y + u y) := hx.eventually.mono (fun y hy => he y hy)
    exact (((hg x hx).1.hasDerivAt.add (hu x hx).1.hasDerivAt).congr_of_eventuallyEq hi).deriv
  have hi : deriv f =ᶠ[𝓝 l] (fun y => deriv g y + deriv u y) :=
    ht.eventually.mono (fun y hy => hp y hy)
  have hd := (((hg l ht).2.1.hasDerivAt.add (hu l ht).2.1.hasDerivAt).congr_of_eventuallyEq hi)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact ((abs_add_le _ _).trans (add_le_add (hg l ht).2.2 (hu l ht).2.2)).trans (by norm_num)

private theorem zero_bound : Controlled (fun _ => 0) := by
  intro l _
  rw [show deriv (fun _ : ℝ => (0:ℝ)) = (fun _ => 0) by funext t; exact deriv_const _ _]
  exact ⟨differentiableAt_const _,differentiableAt_const _,by simp⟩

theorem curvature_of_control (wall_ok : Controlled wall) (arc_ok : ∀ j, Controlled (arc j)) :
    Curvature := by
  intro j l ht
  cases j
  · exact add_bound (arc_ok false) wall_ok (fun _ h => N_eq false h) ht
  · exact add_bound (arc_ok true) zero_bound (fun _ h => N_eq true h) ht

#print axioms curvature_of_control
end
end PKChord

