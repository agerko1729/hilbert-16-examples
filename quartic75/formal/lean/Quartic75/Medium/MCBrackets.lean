import Quartic75.Medium.MCData

/-! # Input certificate for four pairs of chords -/

namespace MidChord
open Set
noncomputable section
set_option autoImplicit false

/-- Signs on four narrow, disjoint windows for the right wall contact.
    Derivative estimates are deduced from the secant slopes. -/
structure Brackets where
  lo : Fin 4 → ℝ
  hi : Fin 4 → ℝ
  sign : Fin 4 → ℝ
  abs_sign : ∀ j, |sign j| = 1
  mem_lo : ∀ j, lo j ∈ right
  mem_hi : ∀ j, hi j ∈ right
  ordered : ∀ j, lo j < hi j
  separated : ∀ {j k}, j < k → hi j < lo k
  width : ∀ j, hi j - lo j ≤ 1/10^124
  neg : ∀ j, sign j * I (lo j) < -(1/10^192)
  pos : ∀ j, 1/10^192 < sign j * I (hi j)

end
end MidChord

