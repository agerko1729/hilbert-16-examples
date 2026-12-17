import Quartic77.Macro.Axes
import Quartic77.Macro.PrimitiveBounds

/-! # The W mass at the ellipse contacts -/
namespace Low77.Mid
open Quartic77.Fixed
noncomputable section

theorem Prim.odd (x : ℝ) : V (-x) = -V x := by
  simp only [V,den,mul_neg,Real.arctan_neg,neg_sq]
  ring

open Prim
open LowChord.Mid.Prim (poly appr) in
set_option maxHeartbeats 1500000 in
theorem w_ends {u v : ℝ} (hu : |u-epX false| ≤ 1/10^12) (hv : |v-epX true| ≤ 1/10^12) :
    511300 ≤ V (X false v) - V (X false u) ∧
    V (X false v) - V (X false u) ≤ 511500 := by
  have h₁ := bound (w_minus hu) (by norm_num [lo]) (Or.inr (by norm_num [lo]))
  have h₂ := bound (w_plus hv) (by norm_num [lo]) (Or.inl (by norm_num [hi]))
  rw [odd] at h₁
  norm_num [vL,vU,lo,hi,tangentApprox,appr,poly] at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem w_mass {u v : ℝ} (hu : |u-epX false| ≤ 1/10^12) (hv : |v-epX true| ≤ 1/10^12) :
    511300 ≤ (∫ s in X false u..X false v, W₀ s) ∧
    (∫ s in X false u..X false v, W₀ s) ≤ 511500 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Prim.derivative t) (Prim.cont.intervalIntegrable _ _)]
  exact w_ends hu hv

end
end Low77.Mid
