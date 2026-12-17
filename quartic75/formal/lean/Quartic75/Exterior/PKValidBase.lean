import Quartic75.Exterior.PKArcData

/-! # Integer residual inequalities for a panel at a fixed turn -/
namespace PKChord.Cert
open MidChord.Poly
set_option autoImplicit false

/-- Lower bound for the scaled K coordinate at the turn, using the fit at zero. -/
def tauLower (r0 : ℤ) : ℤ := (tauM r0).p.headD 0 - (tauM r0).err

structure ArcData.Valid (s : ArcData) (r0 u0 : ℤ) (digits : ℕ) (sym : Bool) : Prop where
  le : s.a ≤ s.b
  vpos : wt s.v.tail ≤ s.v.headD 0
  wpos : wt s.w.tail ≤ s.w.headD 0
  ini : |atZ s.j (-1)-s.ji| * (10^digits*100000) ≤ 2*tauLower r0
  term : |atZ s.j 1-s.jf| * (10^digits*100000) ≤ 2*tauLower r0
  ode : (s.ode r0 u0).absSize * (10^digits*100000) ≤ tauLower r0
  v_res : (s.vres r0 u0).absSize * 10^digits ≤ S
  w_res : (s.wres r0 u0).absSize * 10^digits ≤ S
  r_res : (s.density r0 u0 sym).absSize * 10^digits ≤ S

end PKChord.Cert
