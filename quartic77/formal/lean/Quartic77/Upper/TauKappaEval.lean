import Quartic77.Upper.TauField
import Quartic77.Upper.TauKappa
import Quartic77.Full.FOForm

/-! Cartesian interpretation of the angular sign calculation. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

variable (x y : ℝ)
local notation "z" => Term.val false x y
local notation "X" => Fixed.Aux.U x y
local notation "Y" => Fixed.Aux.W x y

theorem tp_eq : z tp = Clear.tp x := by
  simp only [tp,square,Term.val,base,num,Chord.center,Clear.tp,Int.cast_ofNat];ring
theorem ou_eq : z ou = Full77.ou X Y := by
  simp only [ou,square,Term.val,base,num,Chord.center,Q_eq,u_eq,w_eq,
    Full77.ou,Fixed.Aux.A2,one,one_mul,pow_two]
theorem ow_eq : z ow = Full77.ow X Y := by
  simp only [ow,square,Term.val,base,num,Chord.center,Q_eq,u_eq,w_eq,
    Full77.ow,Fixed.Aux.A1,one,one_mul,pow_two]
theorem fcurl_eq : z fcurl = Full77.curl X Y := by
  simp only [fcurl,Term.val,base,num,Chord.center,Q_eq,K_eq,u_eq,w_eq,ou_eq,ow_eq,
    Full77.curl,one,mul_one,Int.cast_ofNat]
theorem i_eq : z i = -2*Y*(Chart.m*Chart.K x y+Full77.q*Chart.Q x y) := by
  simp only [i,Term.val,Q_eq,K_eq,w_eq,Int.cast_ofNat,Int.cast_neg,Chart.m_eq];rfl
theorem j_eq : z j = 2*X*(Chart.m*Chart.K x y+Full77.p*Chart.Q x y) := by
  simp only [j,Term.val,Q_eq,K_eq,u_eq,Int.cast_ofNat,Chart.m_eq];rfl
theorem kappa_eq : z kappa =
    Chart.m*(Chart.Q x y*Chart.K x y)*Full77.curl X Y +
    (Data.g:ℝ)*Chart.m*(Chart.K x y)^2*Fixed.Aux.dQ X Y (z i) (z j)
    - Clear.tp x*(Full77.c*z i+Full77.e*z j)*(Chart.Q x y*Chart.K x y)
    + Fixed.Aux.T x*(Fixed.Aux.dQ X Y (z i) (z j)*Chart.K x y +
      Chart.Q x y*Fixed.Aux.dK X Y (z i) (z j)) := by
  simp only [kappa,square,Term.val,fcurl_eq,Q_eq,K_eq,dq_eq,dk_eq,T_eq,tp_eq,pow_two,
    Chart.m_eq,Int.cast_ofNat];rfl

end Tau

end
end Quartic77.Upper
