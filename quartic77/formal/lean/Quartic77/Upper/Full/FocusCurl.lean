import Quartic77.Upper.Full.FocusForm
import Quartic77.Upper.Full.Separation

/-! Algebraic relation between the curl and the cofactor. -/
namespace Whole77.Focus.Fn
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable (E u w : ℝ)

theorem form_curl :
    (JNU E u w-AW E u w)*D E u w-JN E u w*DU E u w+A E u w*DW E u w=
      sg E u w*ll E u w*C E u w := by
  have ha : zzU E u w=zu E u w := by unfold zzU zu;ring
  have hb : zzW E u w=zw E u w := by unfold zzW zw;ring
  have hc : rsU E u w=ru E u w := by unfold rsU ru kkU;ring
  have hd : rsW E u w=rw1 E u w := by unfold rsW rw1 kkW;ring
  unfold JNU AW JN A DU DW BU BW C H0 H1 D NU NW NWU NUW llU llW yyU yyW RWU RUW
  simp only [SU,SW,RU,RW,S,ha,hb,hc,hd]
  ring

theorem speed_eq : NUU E u w * L3 E u w - NU E u w * L3U E u w =
    (ll E u w)^2*speed E u w := by
  unfold L3 L3U speed; ring

theorem pull (i j : ℝ) (hl : ll eps u w ≠ 0) :
    ll eps u w*Aux.alpha (xx eps u w) (yy eps u w) (c*i+e*j) (-e*i+c*j) =
      NU eps u w*i+NW eps u w*j := by
  have hU (r s : ℝ) : Aux.U (c*r+e*s) (-e*r+c*s) = r := by
    unfold Aux.U
    linear_combination r*rot
  have hW (r s : ℝ) : Aux.W (c*r+e*s) (-e*r+c*s) = s := by
    unfold Aux.W
    linear_combination s*rot
  have ha : Aux.U (xx eps u w) (yy eps u w)=u := hU u w
  have hb : Aux.W (xx eps u w) (yy eps u w)=w := hW u w
  have hc : Aux.omegaStar u w i j + eps*Aux.b (xx eps u w)*(c*i+e*j) =
      hu eps u w*i+hw eps u w*j := by
    unfold Aux.omegaStar Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.correction Aux.b
    unfold hu hw omU omW b
    rw [show zz eps u w=Aux.Q u w from rfl,show kk eps u w=Aux.K u w from rfl]
    ring
  have hd : Aux.dKstar u w i j = ru eps u w*i+rw1 eps u w*j := by
    unfold Aux.dKstar Aux.dK Aux.shift ru rw1;ring
  have ht : Aux.T (xx eps u w)=T eps u w := by unfold Aux.T T;ring
  simp only [Aux.alpha,ha,hb,hU,hW,show (Data.eps:ℝ)=eps from rfl,hc,hd,ht,
    show Aux.Q u w=zz eps u w from rfl,show Aux.Kstar u w=rs eps u w from rfl,
    show Aux.L (yy eps u w)=ll eps u w from rfl,show Aux.sigma=sg eps u w from rfl]
  unfold NU NW RU RW S zu zw Aux.dQ
  field_simp
  ring

end
end Whole77.Focus.Fn
