import Quartic77.Flow.CCPolarBase

/-! # Extension of Flow.CCPolarBase down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
open Set Function Real
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Ioo (1/10^4042) 6 ∧ A j b s r = h)

theorem R_period {j b : Bool} {s h : ℝ} (_hh : h ∈ Ioo (1/10^4037:ℝ) 33) :
    R j b (s+2*Real.pi) h = R j b s h := by
  simp only [R,A_period]

end
end Center77.Wider
