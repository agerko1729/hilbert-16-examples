import Quartic77.Upper.Exterior.DividedRad
import Quartic77.Exterior.RingBase

/-! # Cancellation of the two moving-wall endpoints -/
namespace Lower77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set Filter MeasureTheory
open ChordForm (wallPsi wallF wallU_deriv wallW_deriv psi df dzCoeff)
open Peak77.Nominal (wallBase)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}
local notation "m" => Chart.m

def edge (s : ℝ) := Ring77.cut s-(Data.g:ℝ)/Q s
def pot (s : ℝ) := Ring77.wallPot s-wallBase s
def endflux (F z : ℝ) := uD F z-wD F z

private theorem wall_cont (hq : 0 < Q s) (hk : K s < 0) : ContinuousAt wallPsi s := by
  have hu := (wallU_deriv s).continuousAt
  have hw := (wallW_deriv s).continuousAt
  have hz : ContinuousAt (fun x => Aux.Q (wallU x) (wallW x)) s := by unfold Aux.Q; fun_prop
  have ht : ContinuousAt (fun x => Aux.K (wallU x) (wallW x)) s := by unfold Aux.K; fun_prop
  have hq' : Aux.Q (wallU s) (wallW s) ≠ 0 := hq.ne'
  have hk' : Aux.K (wallU s) (wallW s) ≠ 0 := hk.ne
  have he := mul_ne_zero hq' hk'
  unfold wallPsi psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := assumption)

theorem Good.wall_value (ht : Good F) :
    (∫ s in l F..r F, wallPsi s)+wallBase (l F)-wallBase (r F)=pot (r F)-pot (l F) := by
  have hc : ContinuousOn wallPsi (Icc (l F) (r F)) := fun _ hs =>
    (wall_cont (ht.wall hs).1 (ht.wall hs).2).continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=Ring77.wallPot) (by
    rw [uIcc_of_le ht.contacts.order.le]
    exact fun _ hs => Ring77.wallPot_der (ht.wall hs).1 (ht.wall hs).2)
    (hc.intervalIntegrable_of_Icc ht.contacts.order.le)
  rw [hd,pot,pot]
  ring

theorem pot_eq (hq : 0 < Q s) (hk : K s < 0) : wallF s = m*(edge s-pot s) := by
  let v := ChordForm.E (Q s) (wallU s) (wallW s)
  change (m*(v-(Data.g:ℝ)*K s)-Aux.T s)/(Q s*K s) = m*
    ((Ring77.cut s-(Data.g:ℝ)/Q s)-
    (Ring77.cut s+(Aux.T s/(m*Q s*K s)-(Data.g:ℝ)*m/Q s)-(v/(Q s*K s)-(Data.g:ℝ)*m/Q s)))
  field_simp [Chart.m_pos.ne',hq.ne',hk.ne]
  ring

private theorem end_flux (hs : s < Low77.epX false) (hk : K s < 0) (he : Contact.height s = F) :
    dzCoeff (Q s) (K s) (wallU s) (wallW s) = (Data.g:ℝ)*m/(Q s)^2 + endflux F (Q s) := by
  have ha := Peak77.Nominal.axis_eq (u:=wallU s) (w:=wallW s) hk he
  have hb := Peak77.Nominal.kAt_eq (u:=wallU s) (w:=wallW s) hk he
  change uAbs F (Q s)=|wallU s| ∧ wAbs F (Q s)=|wallW s| at ha
  change kAt F (Q s) = -K s at hb
  rw [abs_of_neg (signs hs).1,abs_of_neg (signs hs).2] at ha
  rw [dzCoeff,endflux,uD,wD,ha.1,ha.2,hb]
  ring

private theorem pot_der (hq : 0 < Q s) (hk : K s < 0) (hs : s < Low77.epX false)
    (he : Contact.height s = F) :
    HasDerivAt pot (m*(edge s-pot s)*deriv Contact.height s+endflux F (Q s)*Q' s) s := by
  have hu := ChordForm.wall_deriv hq.ne' hk.ne
  have hv := (hasDerivAt_const s ((Data.g:ℝ)*m)).div (Late77.Wall.qd s) hq.ne'
  apply ((Ring77.wallPot_der hq hk).sub (hu.sub hv)).congr_deriv
  change wallPsi s-(wallPsi s-(wallF s*deriv Contact.height s+
    dzCoeff (Q s) (K s) (wallU s) (wallW s)*Q' s)-
    (0*Q s-(Data.g:ℝ)*m*Q' s)/Q s^2) = _
  rw [pot_eq hq hk,end_flux hs hk he]
  ring

private theorem moving {g : ℝ → ℝ} (hq : 0 < Q (g F)) (hk : K (g F) < 0)
    (hs : g F < Low77.epX false) (he : ∀ᶠ u in 𝓝 F, Contact.height (g u) = u)
    (hg : DifferentiableAt ℝ g F) :
    HasDerivAt (fun v => pot (g v))
      (m*(edge (g F)-pot (g F)) + endflux F (Q (g F))*deriv (Q ∘ g) F) F := by
  have hd := ((PK77.Move.wall_der hq hk).differentiableAt.hasDerivAt.comp _ hg.hasDerivAt)
  have hi := hd.unique ((hasDerivAt_id' F).congr_of_eventuallyEq he)
  have hp := ((Late77.Wall.qd (g F)).comp _ hg.hasDerivAt).deriv
  apply ((pot_der hq hk hs he.self_of_nhds).comp _ hg.hasDerivAt).congr_deriv
  rw [hp,add_mul,mul_assoc (m*_ ),hi,mul_one,mul_assoc]

theorem Good.left_der (ht : Good F) :
    HasDerivAt (fun v => pot (l v)) (m*(edge (l F)-pot (l F)) + endflux F (Z F)*deriv Z F) F :=
  moving ht.contacts.left.1 ht.contacts.left.2 (ht.contacts.order.trans ht.right)
    (ht.near.mono fun _ hu => hu.contacts.lo) ht.walls.d1.differentiableAt

theorem Good.right_der (ht : Good F) :
    HasDerivAt (fun v => pot (r v)) (m*(edge (r F)-pot (r F)) + endflux F (Y F)*deriv Y F) F :=
  moving ht.contacts.right.1 ht.contacts.right.2 ht.right
    (ht.near.mono fun _ hu => hu.contacts.hi) ht.walls.d2.differentiableAt

end
end Lower77
