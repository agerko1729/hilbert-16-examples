import Quartic75.Exterior.PELabel
import Quartic75.Exterior.PEReduction
import Quartic75.Exterior.PEBody
import Quartic75.Exterior.PEWall
import Quartic75.Exterior.PECrest
import Quartic75.Exterior.PEReference

/-! # Variation of the test derivative on each short interval -/
namespace PeakEarly
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {x y : ℝ}

private theorem near (ht : Window x) :
    |deriv test x - (deriv body x + deriv approxWall x)| ≤ 1/10^7 := by
  have hh : test =ᶠ[𝓝 x] (fun t => body t + wall t + shift t + crest t + LowChord.ref t) :=
    ht.good.eventually.mono (fun _ hu => hu.test_eq)
  have hd := ((((ht.body_diff.hasDerivAt.add ht.wall_diff.hasDerivAt).add ht.shift_diff.hasDerivAt).add
    ht.good.crest_der.hasDerivAt).add (ref_der x).differentiableAt.hasDerivAt).congr_of_eventuallyEq hh
  rw [hd.deriv,abs_le]
  have h1 := abs_le.mp ht.wall_der_err
  have h2 := abs_le.mp ht.good.crest_slope
  have h3 := abs_le.mp ht.ref_slope
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

private theorem variation {g : ℝ → ℝ}
    (hd : ∀ {x}, Window x → DifferentiableAt ℝ g x) (hc : ∀ {x}, Window x → |deriv g x| ≤ 10^32)
    (hx : Window x) (hy : Window y) (he : |x-y| ≤ 1/10^38) : |g x-g y| ≤ 1/10^6 := by
  have h {t} (ht : t ∈ uIcc x y) : Window t := by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h] at ht
      exact ⟨hx.1.trans (Real.exp_le_exp.mpr ht.1),(Real.exp_le_exp.mpr ht.2).trans hy.2⟩
    · rw [uIcc_of_ge h] at ht
      exact ⟨hy.1.trans (Real.exp_le_exp.mpr ht.1),(Real.exp_le_exp.mpr ht.2).trans hx.2⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => hd (h ht))
    (show ∀ t ∈ uIcc x y, ‖deriv g t‖ ≤ 10^32 from fun t ht => hc (h ht))
    (convex_Icc _ _) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  linarith only [he,hh]

theorem oscillation : Oscillation := by
  intro x y hx hy he
  have h1 := abs_le.mp (variation Window.body_der_diff Window.body_bound hx hy he)
  have h2 := abs_le.mp (variation Window.approxWall_der_diff Window.approxWall_bound hx hy he)
  have h3 := abs_le.mp (near hx)
  have h4 := abs_le.mp (near hy)
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

#print axioms oscillation
end
end PeakEarly

