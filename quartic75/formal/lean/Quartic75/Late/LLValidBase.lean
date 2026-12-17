import Quartic75.Late.LLArcData

/-! # Integer residual inequalities for a panel at a fixed turn -/
namespace LateChord.Cert
open MidChord.Poly
set_option autoImplicit false

/-- Lower bound for the scaled K coordinate at the turn, using the fit at zero. -/
def tauLower (r0 : ℤ) : ℤ := (tauM r0).p.headD 0 - (tauM r0).err

structure ArcData.Valid (s : ArcData) (r0 : ℤ) (digits : ℕ) (sym : Bool) : Prop where
  le : s.a ≤ s.b
  vpos : wt s.v.tail ≤ s.v.headD 0
  vbound : s.v.headD 0 + wt s.v.tail ≤ 10*S
  wpos : wt s.w.tail ≤ s.w.headD 0
  wbound : s.w.headD 0 + wt s.w.tail ≤ S
  ini : |atZ s.j (-1)-s.ji| * (10^digits*100000) ≤ 2*tauLower r0
  term : |atZ s.j 1-s.jf| * (10^digits*100000) ≤ 2*tauLower r0
  ode : s.ode.absSize * (10^digits*100000) ≤ tauLower r0
  v_res : (s.vres r0).absSize * 10^digits ≤ S
  w_res : (s.wres r0).absSize * 10^digits ≤ S
  r_res : (s.density r0 sym).absSize * 10^digits ≤ S

end LateChord.Cert
