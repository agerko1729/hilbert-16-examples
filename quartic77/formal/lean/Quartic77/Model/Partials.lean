import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Calculus in two real coordinates

Adapted from Quartic75.Flow.LMPolarDeriv with no field-specific imports.
-/
namespace Cap77
noncomputable section
open Function Set Filter
open scoped Topology
set_option autoImplicit false

def d1 (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => f z y) x
def d2 (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (f x) y

section
variable {f : ℝ → ℝ → ℝ} {s r : ℝ}

theorem d1_eq (hf : DifferentiableAt ℝ (uncurry f) (s,r)) :
    d1 f s r = fderiv ℝ (uncurry f) (s,r) (1,0) := by
  have h : HasDerivAt (fun z => f z r) (fderiv ℝ (uncurry f) (s,r) (1,0)) s :=
    hf.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,r)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))
  exact h.deriv

theorem d2_eq (hf : DifferentiableAt ℝ (uncurry f) (s,r)) :
    d2 f s r = fderiv ℝ (uncurry f) (s,r) (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))).deriv

theorem d1_has (hf : DifferentiableAt ℝ (uncurry f) (s,r)) :
    HasDerivAt (fun z => f z r) (d1 f s r) s := by
  rw [d1_eq hf]
  exact hf.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,r)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))

theorem d2_has (hf : DifferentiableAt ℝ (uncurry f) (s,r)) :
    HasDerivAt (f s) (d2 f s r) r := by
  rw [d2_eq hf]
  exact hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))

theorem along {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (x t,y t))
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun z => f (x z) (y z)) (d1 f (x t) (y t)*x' + d2 f (x t) (y t)*y') t := by
  rw [d1_eq hf,d2_eq hf]
  have H := hf.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)
  have he : (x',y') = x' • ((1,0):ℝ × ℝ) + y' • ((0,1):ℝ × ℝ) := by ext <;> simp
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm x',mul_comm y'] at H
  exact H

theorem d1_smooth (hf : ContDiffAt ℝ 2 (uncurry f) (s,r)) :
    ContDiffAt ℝ 1 (uncurry (d1 f)) (s,r) := by
  have h : ContDiffAt ℝ 1 (fun p => fderiv ℝ (uncurry f) p (1,0)) (s,r) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with p hp
  exact d1_eq (hp.differentiableAt (by norm_num))

theorem d2_smooth (hf : ContDiffAt ℝ 2 (uncurry f) (s,r)) :
    ContDiffAt ℝ 1 (uncurry (d2 f)) (s,r) := by
  have h : ContDiffAt ℝ 1 (fun p => fderiv ℝ (uncurry f) p (0,1)) (s,r) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with p hp
  exact d2_eq (hp.differentiableAt (by norm_num))
end

namespace Polar

/-- A lower derivative bound also controls the inverse quantitatively. -/
theorem growth {f : ℝ → ℝ} {a b C : ℝ} (ha : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ Icc a b, C ≤ deriv f x) :
    C*(b-a) ≤ f b - f a := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => h x (interior_subset hx)) a ⟨le_rfl,ha⟩ b ⟨ha,le_rfl⟩ ha

end Polar

end
end Cap77
