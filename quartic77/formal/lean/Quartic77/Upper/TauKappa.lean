import Quartic77.Upper.TauWord

/-! Numerator of the derivative of the angular primitive at contact. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

open Term (extra int)
local infixl:65 " +ₜ " => Term.add
local infixl:65 " -ₜ " => Term.sub
local infixl:70 " *ₜ " => Term.mul

def tp := base .t1 +ₜ base .t3 *ₜ int 3 *ₜ square Term.x +ₜ
  base .t5 *ₜ int 5 *ₜ square (square Term.x)
def ou := Q *ₜ (w -ₜ base .a5 *ₜ u) *ₜ u -ₜ
  (base .a3 +ₜ base .a4 *ₜ Q +ₜ base .a5 *ₜ square Q)
def ow := Q *ₜ (w -ₜ base .a5 *ₜ u) *ₜ w +ₜ
  (base .a0 +ₜ base .a1 *ₜ Q +ₜ square Q)
def fcurl :=
  int 2 *ₜ u *ₜ (K +ₜ base .p *ₜ Q) *ₜ ow -ₜ int 2 *ₜ w *ₜ (K +ₜ base .q *ₜ Q) *ₜ ou -ₜ
  Q *ₜ K *ₜ (u *ₜ (int 2 *ₜ base .a1 +ₜ int 5 *ₜ Q) +ₜ
    w *ₜ (int 2 *ₜ base .a4 +ₜ int 5 *ₜ base .a5 *ₜ Q))
def i := int (-2) *ₜ w *ₜ (int 2789 *ₜ K +ₜ base .q *ₜ Q)
def j := int 2 *ₜ u *ₜ (int 2789 *ₜ K +ₜ base .p *ₜ Q)
def kappa :=
  int 2789 *ₜ (Q *ₜ K) *ₜ fcurl +ₜ base .g *ₜ int 2789 *ₜ square K *ₜ dq i j
    -ₜ tp *ₜ (base .c *ₜ i +ₜ base .e *ₜ j) *ₜ (Q *ₜ K)
    +ₜ T *ₜ (dq i j *ₜ K +ₜ Q *ₜ dk i j)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
theorem kappa_hi : kappa.hi ≤ -(10:ℤ)^64 := by decide +kernel

variable {x y : ℝ}
theorem Near.kappa_neg (h : Near x y) (k : Bool) : kappa.val k x y ≤ -Clear.dec 316 := by
  have hi : (kappa.hi:ℝ) ≤ -(10:ℝ)^64 := by exact_mod_cast kappa_hi
  have hh := (kappa.bounds k h).2.trans hi
  apply le_of_mul_le_mul_left _ Chord.Mreal
  refine hh.trans_eq ?_
  rw [Chord.Mval,Clear.dec,one_div_pow,mul_neg,mul_one_div,
    show (10:ℝ)^380 = 10^64*10^316 from pow_add _ 64 316,mul_div_cancel_right₀ _ (by positivity)]


end Tau

end
end Quartic77.Upper
