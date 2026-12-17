import Quartic75.Medium.MCSample7
import Quartic75.Medium.MCVerifyBase

/-! # Integer checks for right test 4 -/
namespace MidChord.Check
open Poly
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem integer7 : 4*S^2 < (1:ℤ)*sample7.integral*10^192 := by decide +kernel

theorem valid7 : Valid sample7 where
  k := by decide +kernel
  u := by decide +kernel
  w := by decide +kernel
  r := by decide +kernel
  upos := by decide +kernel
  wneg := by decide +kernel
  ini := by decide +kernel
  term := by decide +kernel
  ode := by decide +kernel
  usq := by decide +kernel
  wsq := by decide +kernel
  r_res := by decide +kernel

#print axioms valid7
end MidChord.Check
