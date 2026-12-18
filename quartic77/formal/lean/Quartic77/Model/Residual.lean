import Quartic77.Model.Proposal

/-! # Two uniform bounds for the residual of the chord primitive -/
namespace Quartic77.Chord.Proposal

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

theorem inner_residual : Bi.weight (10^7) residual.data + residual.err ≤ 10^45 := by
  decide +kernel

theorem outer_residual : Bi.weight 1 residual.data + residual.err ≤ 10^214 := by
  decide +kernel

end Quartic77.Chord.Proposal
