import Quartic75.Exterior.PKHeight
import Quartic75.Exterior.EPScalarBase

/-! # Sign and width certificate for one logarithmic turn interval -/

namespace PKChord
noncomputable section
open Set Quartic75
set_option autoImplicit false

def widthMax : Fin 4 → ℝ := ![4/10^52,4/10^58,4/10^65,4/10^84]
def margin : Fin 4 → ℝ := ![1/10^66,1/10^75,1/10^88,1/10^126]

structure Bracket (j : Bool) where
  lo : ℝ
  hi : ℝ
  sign : ℝ
  tier : Fin 4
  abs_sign : |sign| = 1
  ordered : lo < hi
  good : ∀ l ∈ Icc lo hi, Good l
  mem_lo : h lo ∈ Peak75.Scalar.launch j
  mem_hi : h hi ∈ Peak75.Scalar.launch j
  width : hi-lo ≤ widthMax tier
  neg : sign*N j lo < -margin tier
  pos : margin tier < sign*N j hi

theorem Bracket.good_lo {j : Bool} (B : Bracket j) : Good B.lo := B.good _ ⟨le_rfl,B.ordered.le⟩
theorem Bracket.good_hi {j : Bool} (B : Bracket j) : Good B.hi := B.good _ ⟨B.ordered.le,le_rfl⟩

theorem Bracket.mem {j : Bool} (B : Bracket j) {l : ℝ} (hl : l ∈ Icc B.lo B.hi) :
    h l ∈ Peak75.Scalar.launch j := by
  have he := (B.good l hl).scale
  exact ⟨B.mem_hi.1.trans_le (h_anti.antitoneOn he B.good_hi.scale hl.2),
    (h_anti.antitoneOn B.good_lo.scale he hl.1).trans_lt B.mem_lo.2⟩

end
end PKChord

