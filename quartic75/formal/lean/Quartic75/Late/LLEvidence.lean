import Quartic75.Late.LLProbeData

/-! # Endpoint evidence supplied by the panel certificates -/

namespace LateChord.Cert
open MidChord.Poly.Model
set_option autoImplicit false

structure Evidence (r0 a0 b0 sa0 sb0 : ℤ) (d mag : ℕ) (i : ℤ) : Prop where
  anchor : Anchor (ell r0) (val a0) (val b0) (val sa0) (val sb0) (1/10^d)
  signed : 1/10^mag < (i:ℝ)*N (ell r0)

namespace P10
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 1
end P10

namespace P11
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 (-1)
end P11

namespace P20
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 (-1)
end P20

namespace P21
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 1
end P21

namespace P30
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 1
end P30

namespace P31
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 75 57 (-1)
end P31

namespace P40
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 89 70 (-1)
end P40

namespace P41
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 89 70 1
end P41

namespace P50
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 125 106 1
end P50

namespace P51
abbrev Evidence := Cert.Evidence r0 a0 b0 sa0 sb0 125 106 (-1)
end P51

end LateChord.Cert

