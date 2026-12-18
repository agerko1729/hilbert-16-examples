import Quartic77.Upper.Chord.Scale

/-! # Integral residual bounds for seven additional chord sizes -/
namespace Quartic77.Chord.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem residual1000000 : allowance 1000000 ≤ 10^92 := by decide +kernel
theorem residual100000 : allowance 100000 ≤ 10^117 := by decide +kernel
theorem residual10000 : allowance 10000 ≤ 10^135 := by decide +kernel
theorem residual1000 : allowance 1000 ≤ 10^153 := by decide +kernel
theorem residual100 : allowance 100 ≤ 10^171 := by decide +kernel
theorem residual10 : allowance 10 ≤ 10^190 := by decide +kernel
theorem residual2 : allowance 2 ≤ 10^208 := by decide +kernel

end Quartic77.Chord.Exact
