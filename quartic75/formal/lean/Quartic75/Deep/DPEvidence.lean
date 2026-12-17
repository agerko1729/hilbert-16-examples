import Quartic75.Deep.DPProbeData

/-! # Endpoint evidence supplied by the panel certificates -/

namespace DeepChord.Cert
open MidChord.Poly.Model
set_option autoImplicit false

structure Evidence (r0 a0 b0 sa0 sb0 : ℤ) (d mag : ℕ) (i : ℤ) : Prop where
  anchor : Anchor (ell r0) (val a0) (val b0) (val sa0) (val sb0) (1/10^d)
  signed : 1/10^mag < (i:ℝ)*N (ell r0)

namespace P10
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 186 160 (-1)
end P10

namespace P11
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 186 160 1
end P11

end DeepChord.Cert

