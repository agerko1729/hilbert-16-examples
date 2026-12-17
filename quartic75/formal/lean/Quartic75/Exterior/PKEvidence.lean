import Quartic75.Exterior.PKProbeData

/-! # Statements certifying each peak integral -/
namespace PKChord.Cert
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Evidence (full : Bool) (b0 a0 l0 r0 sr0 sl0 : ℤ) (digits mag : ℕ) (i : ℤ) : Prop where
  anchor : Anchor (ell b0) (val a0) (val l0) (val r0) (val sr0) (val sl0) (1/10^digits)
  signed : 1/10^mag < (i:ℝ)*N full (ell b0)

namespace P00
abbrev Evidence := Cert.Evidence true b0 a0 l0 r0 sr0 sl0 90 66 (-1)
end P00

namespace P01
abbrev Evidence := Cert.Evidence true b0 a0 l0 r0 sr0 sl0 90 66 1
end P01

namespace P10
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 1
end P10

namespace P11
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 (-1)
end P11

namespace P20
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 (-1)
end P20

namespace P21
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 1
end P21

namespace P30
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 1
end P30

namespace P31
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 90 66 (-1)
end P31

namespace P40
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 98 75 (-1)
end P40

namespace P41
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 98 75 1
end P41

namespace P50
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 112 88 1
end P50

namespace P51
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 112 88 (-1)
end P51

namespace P60
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 150 126 (-1)
end P60

namespace P61
abbrev Evidence := Cert.Evidence false b0 a0 l0 r0 sr0 sl0 150 126 1
end P61

end PKChord.Cert
