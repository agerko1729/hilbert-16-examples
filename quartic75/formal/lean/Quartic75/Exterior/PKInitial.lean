import Quartic75.Exterior.PKData

/-! # Initial inequalities for validating a peak anchor -/
namespace PKChord.Cert
set_option autoImplicit false

structure Initial (l a0 sr sl tol : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_le : tol ≤ 1/10^80
  scale : 1/10^36 < tau l ∧ tau l < 66/10000
  turn : 91965/100000 < b l ∧ b l < 9203/10000
  low : 825/1000 < a0 ∧ a0 < 9178/10000
  lower : 25/1000 < sr ∧ sr < 44/100
  upper : 51/100 < sl ∧ sl < 96/100

end PKChord.Cert


