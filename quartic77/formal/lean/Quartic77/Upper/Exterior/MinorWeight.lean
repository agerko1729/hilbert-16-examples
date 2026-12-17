import Quartic77.Upper.Exterior.Minor
import Quartic77.Upper.Exterior.WallConcave
import Quartic77.Upper.Exterior.SlopeFlow

/-!
# An exact primitive for a wall defect

The primitive vanishes to first order at tangency. The weight
is one at either contact, so its endpoint difference is the
unweighted period of the smaller piece of the oval.
-/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set MeasureTheory
open ChordForm (wallPsi wallF dzCoeff)
open Low77.Fractions (sl sr)
open Peak77.Nominal (minor Positive prim flux_cont prim_diff)
noncomputable section
set_option autoImplicit false
variable {F s l r z R : ℝ} {j : Bool}
local notation "m" => Chart.m

def rate (s : ℝ) := m*Q' s/Q s
def drift (s : ℝ) := K' s+rate s*K s
def k (F s : ℝ) := kAt F (Q s)
def gap (F s : ℝ) := K s+k F s
def weight (F s : ℝ) := Real.exp (m*(Contact.height s-F))
def loss (s : ℝ) := (H₂ (Q s)*wallU s-H₁ (Q s)*wallW s)/(Q s^2*K s)
def tame (R s : ℝ) := Late77.corrected R s+(Data.g:ℝ)*Q' s/Q s^2

def value (j : Bool) (R F s : ℝ) := weight F s * (edge s-pot s)-edge s-
  R*(weight F s-m*Contact.height s)+sign j*prim (endflux F) (Q s)

theorem k_pos (F s : ℝ) : 0 < k F s := Real.exp_pos _

theorem contact_weight (h : Contact.height s = F) : weight F s = 1 := by
  simp [weight,h]

theorem weight_k (hs : ok s) (F : ℝ) : weight F s * k F s = -K s := by
  unfold weight k kAt
  rw [←Real.exp_add,show m*(Contact.height s-F)+m*(F-Real.log (Q s))=Real.log (K s) by
    change m*(Real.log (Q s)+Real.log (K s)/m-F)+m*(F-Real.log (Q s))=_
    field_simp [Chart.m_pos.ne']
    ring,←Real.log_neg_eq_log,Real.exp_log (neg_pos.mpr hs.2)]

theorem weight_eq (hs : ok s) (F : ℝ) : weight F s = -K s/k F s :=
  (eq_div_iff (k_pos F s).ne').mpr (weight_k hs F)

theorem gap_eq (hs : ok s) (F : ℝ) : gap F s = -(weight F s-1)*k F s := by
  unfold gap
  linarith only [weight_k hs F]

theorem gap_zero (hs : ok s) (ht : Contact.height s = F) : gap F s = 0 := by
  rw [gap_eq hs F,contact_weight ht]; ring

theorem weight_ge (h : F+(s-l)*(r-s) ≤ Contact.height s) (hs : s ∈ Icc l r) :
    (s-l)*(r-s) ≤ weight F s-1 := by
  have hv := Real.add_one_le_exp (m*(Contact.height s-F))
  change m*(Contact.height s-F)+1 ≤ weight F s at hv
  rw [Chart.m_eq] at hv
  linarith only [hv,h,mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]

theorem k_der (hs : ok s) (F : ℝ) : HasDerivAt (k F) (-rate s*k F s) s := by
  apply ((Flow.k_der F hs.1).comp s (Late77.Wall.qd s)).congr_deriv
  unfold rate k
  ring

theorem gap_der (hs : ok s) (F : ℝ) : HasDerivAt (gap F) (drift s-rate s*gap F s) s := by
  apply ((Late77.Wall.kd s).add (k_der hs F)).congr_deriv
  unfold drift gap
  ring

private theorem edge_der (hs : ok s) (R : ℝ) :
    HasDerivAt edge (tame R s + R*m*deriv Contact.height s) s := by
  have h := (Low77.Fractions.exterior_der hs.1 hs.2).sub
    ((hasDerivAt_const s (Data.g:ℝ)).div (Late77.Wall.qd s) hs.1.ne')
  have hj := ((Late77.Wall.qd s).log hs.1.ne').add (((Late77.Wall.kd s).log hs.2.ne).div_const m)
  apply h.congr_deriv
  have he : deriv Contact.height s = Q' s/Q s + K' s/K s/m := hj.deriv
  rw [he,tame,Late77.corrected]
  field_simp [Chart.m_pos.ne']
  ring

private theorem pot_der (hs : ok s) :
    HasDerivAt pot (m*(edge s-pot s)*deriv Contact.height s+loss s*Q' s) s := by
  have hu := ChordForm.wall_deriv hs.1.ne' hs.2.ne
  have hv := (hasDerivAt_const s ((Data.g:ℝ)*m)).div (Late77.Wall.qd s) hs.1.ne'
  apply ((Ring77.wallPot_der hs.1 hs.2).sub (hu.sub hv)).congr_deriv
  change wallPsi s-(wallPsi s-(wallF s*deriv Contact.height s+
    dzCoeff (Q s) (K s) (wallU s) (wallW s)*Q' s)-
    (0*Q s-(Data.g:ℝ)*m*Q' s)/Q s^2) = _
  rw [pot_eq hs.1 hs.2,dzCoeff,loss]
  ring

private theorem flux_der (hz : 0 < z) (F : ℝ) : HasDerivAt (prim (endflux F)) (endflux F z) z := by
  have h : ContinuousOn (endflux F) (Ioi 0) := fun _ hs => (flux_cont F hs).continuousWithinAt
  have hh : ContinuousOn (endflux F) (uIcc 1 z) :=
    h.mono (fun _ hs => (lt_min zero_lt_one hz).trans_le hs.1)
  exact intervalIntegral.integral_hasDerivAt_right hh.intervalIntegrable
    ⟨Ioi 0,Ioi_mem_nhds hz,h.aestronglyMeasurable measurableSet_Ioi⟩ (flux_cont F hz)

theorem value_der (hs : ok s) (j : Bool) (R F : ℝ) :
    HasDerivAt (value j R F) ((weight F s-1)*tame R s+
      Q' s*(sign j*endflux F (Q s)-weight F s*loss s)) s := by
  have ht := (PK77.Move.wall_der hs.1 hs.2).differentiableAt.hasDerivAt
  have hw : HasDerivAt (weight F) (weight F s*(m*deriv Contact.height s)) s :=
    ((ht.sub_const F).const_mul m).exp
  have he := edge_der hs R
  have hv := (((hw.mul (he.sub (pot_der hs))).sub he).sub
    ((hw.sub (ht.const_mul m)).const_mul R)).add
    (((flux_der hs.1 F).comp s (Late77.Wall.qd s)).const_mul (sign j))
  apply hv.congr_deriv
  simp only [Pi.sub_apply]
  ring

theorem lo_value (h : Contacts F l r) (R : ℝ) :
    value false R F r-value false R F l = minor F l r := by
  rw [h.minor_eq,prim_diff (flux_cont F) h.left.1 h.right.1,value,value,
    contact_weight h.lo,contact_weight h.hi,h.lo,h.hi]
  change _ = pot l-pot r+(prim (endflux F) (Q r)-prim (endflux F) (Q l))
  simp only [sign,Bool.false_eq_true,if_false]
  ring

theorem hi_value (h : Positive F l r) (R : ℝ) :
    value true R F r-value true R F l = minor F l r := by
  rw [h.minor_eq,prim_diff (flux_cont F) h.right.1 h.left.1,value,value,
    contact_weight h.lo,contact_weight h.hi,h.lo,h.hi]
  change _ = pot l-pot r+(prim (endflux F) (Q l)-prim (endflux F) (Q r))
  simp only [sign,if_true]
  ring

end
end Lower77.Wall
