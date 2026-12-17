import Quartic77.Upper.Low.Coordinates
import Quartic77.Macro.LOReference
import Quartic77.Macro.Levels

/-! # Cancelling the fixed reference integral on the ellipse -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (epX C X B P H core E0 weight)
noncomputable section
set_option autoImplicit false
variable {F i o x : ℝ} {j : Bool}

def atom (x : ℝ) := Quartic77.Fixed.Dyadic.ChordForm.E (Q x) (wallU x) (wallW x) - Aux.T x/Chart.m
def boundary (x : ℝ) := (Q x)^2788 * atom x
def baseline (j : Bool) (x : ℝ) := sg j*boundary x+int0 true (Q x)-int0 false (Q x)

theorem atom_eq (x : ℝ) :
    atom x = X false x*pol false (Q x)-X true x*pol true (Q x)-core x := by
  unfold atom pol core
  change Aux.A1 (Q x)*wallW x - Aux.A2 (Q x)*wallU x - Aux.T x/Chart.m =
    wallW x*((Data.a0:ℝ)+Data.a1*Q x+Data.a2*(Q x)^2+Low77.beta false*(Q x)^2) -
    wallU x*((Data.a3:ℝ)+Data.a4*Q x+Data.a5*(Q x)^2+Low77.beta true*(Q x)^2) - _
  unfold Aux.A1 Aux.A2
  ring

theorem boundary_eq (x : ℝ) : boundary x =
    X false x*P false (Q x)-X true x*P true (Q x)-(Q x)^2788*core x := by
  rw [boundary,atom_eq,P_eq,P_eq];ring

theorem Hit.pot (h : Hit F x) : pot x = Ring77.cut x + atom x/(Q x*(-K x)) := by
  let v := Quartic77.Fixed.Dyadic.ChordForm.E (Q x) (wallU x) (wallW x)
  change Ring77.cut x+(Aux.T x/(Chart.m*Q x*K x)-(Data.g:ℝ)*Chart.m/Q x)-
    (v/(Q x*K x)-(Data.g:ℝ)*Chart.m/Q x)=Ring77.cut x+(v-Aux.T x/Chart.m)/(Q x*(-K x))
  field_simp [h.pos.ne',h.neg.ne,Chart.m_pos.ne']
  ring

theorem Hit.wal (h : Hit F x) : Lower77.pot x = Ring77.cut x+boundary x/weight F := by
  rw [h.pot,←h.pow,boundary,show (Q x)^2789=(Q x)^2788*Q x by rw [←pow_succ]]
  field_simp [h.pos.ne',h.neg.ne]

theorem ell_B (i j : Bool) : B i (sg j*X i (epX j)) = Q (epX j) := by
  have h := Low77.wall_conic i (epX j)
  have ht : K (epX j)=0 := EllipseRef77.epX_K j
  rw [ht] at h
  rw [Low77.B_eq,mul_pow,sg_sq,one_mul,div_eq_iff (Low77.C_pos i).ne']
  linarith only [h]

theorem signed_int (i j : Bool) (x : ℝ) :
    (∫ t in 0..sg j*x, P i (B i t)) = sg j*(∫ t in 0..x, P i (B i t)) := by
  cases j
  · have he (t : ℝ) : P i (B i (-t)) = P i (B i t) := by rw [Low77.B_eq,Low77.B_eq,neg_sq]
    have h := intervalIntegral.integral_comp_neg (a:=x) (b:=0) (fun t => P i (B i t))
    simp only [he,neg_zero] at h
    simp only [sg,Bool.false_eq_true,if_false,neg_one_mul]
    rw [←h,intervalIntegral.integral_symm]
  · simp only [sg,if_true,one_mul]

theorem ep_mass (i j : Bool) :
    int0 i (Q (epX j)) =
      sg j*(X i (epX j)*P i (Q (epX j))-(∫ t in 0..X i (epX j), P i (B i t))) := by
  have ht := close_ep j
  have h := integral_B i (s:=sg j*X i (epX j))
    (by linarith only [(ht.coord i).1]) (by rw [ell_B];linarith only [ht.Qrange.1])
  rw [ell_B,signed_int] at h
  linarith only [h]

theorem fixed (j : Bool) : baseline j (epX j) = -sg j*E0 (epX j) := by
  rw [baseline,boundary_eq,ep_mass,ep_mass]
  unfold E0 Low77.mass
  rw [Chart.m_eq,show (2789:ℝ)-1=(2788:ℕ) by norm_num,Real.rpow_natCast]
  ring

theorem pressure (h : Domain F) :
    |(baseline true (epX true)+baseline false (epX false))/weight F| ≤ 1 := by
  have ht : (baseline true (epX true)+baseline false (epX false))/weight F = -Low77.ref F := by
    rw [fixed,fixed,Low77.endpoint_reference,Low77.endpoint_reference]
    simp only [sg,Bool.false_eq_true,if_true,if_false,Low77.ref,EllipseRef77.reference]
    ring
  rw [ht,abs_of_pos (neg_pos.mpr (Low77.ref_neg F))]
  linarith only [Low77.ref_small (show -10 ≤ F by linarith only [h.lo])]

end
end Lower77.Low
