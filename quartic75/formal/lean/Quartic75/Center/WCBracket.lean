import Quartic75.Center.WCData

/-! # One narrow window for the right wall abscissa -/

namespace WideChord
open Set
noncomputable section
set_option autoImplicit false

structure Bracket where
  lo : ℝ
  hi : ℝ
  mem_lo : lo ∈ right
  mem_hi : hi ∈ right
  ordered : lo < hi
  width : hi - lo ≤ 1/10^79
  pos : 1/10^100 < I lo
  neg : I hi < -(1/10^100)

end
end WideChord

