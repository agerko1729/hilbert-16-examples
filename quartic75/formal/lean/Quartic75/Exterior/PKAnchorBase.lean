import Quartic75.Exterior.PKData

/-! # Numerical residuals defining a peak anchor -/
namespace PKChord
set_option autoImplicit false

structure Anchor (l a0 l0 r0 sr sl tol : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_le : tol ≤ 1/10^80
  scale : 1/10^36 < tau l ∧ tau l < 66/10000
  turn : 91965/100000 < b l ∧ b l < 9203/10000
  low : 825/1000 < a0 ∧ a0 < 9178/10000
  kleft : 308/10000 < q*(1-a0)-1 ∧ q*(1-a0)-1 < 12/10
  left : -33/100 < l0 ∧ l0 < -12235/100000
  right : -12145/100000 < r0 ∧ r0 < -1167/10000
  dl : den l0 < -2/10
  dr : 2/10 < den r0
  lk : -7/10 < K l0 ∧ K l0 < -14/1000
  rk : -13/1000 < K r0 ∧ K r0 < -(1/10^36)
  lower : 25/1000 < sr ∧ sr < 44/100
  upper : 51/100 < sl ∧ sl < 96/100
  lq : |Q l0-zz (b l) a0 sl| ≤ tol
  rq : |Q r0-zz (b l) a0 sr| ≤ tol
  lj : |K l0*JJ (b l) a0 sl+tau l| ≤ tau l*tol
  rj : |K r0*JJ (b l) a0 sr+tau l| ≤ tau l*tol
  aj : |(q*(1-a0)-1)*JJ (b l) a0 1-tau l| ≤ tau l*tol

end PKChord

