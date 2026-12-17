import Quartic75.Low.LOPower
import Quartic75.Late.LLWallEq

/-! # Derivative of the reference primitive at a wall point -/

namespace LowChord
open Quartic75 Set
open Dyadic.ChordForm (wallU wallW wallU_deriv wallW_deriv)
noncomputable section
set_option autoImplicit false

def core' (t : ℝ) := T' t/Chart.m + ((Data.e:ℝ)*beta false-(Data.c:ℝ)*beta true)*(Q t)^2 +
  (wallW t*beta false-wallU t*beta true)*(2*Q t*Q' t)

theorem core_der (t : ℝ) : HasDerivAt core (core' t) t := by
  have ht := (LateChord.T_der t).div_const Chart.m
  have hw := (wallW_deriv t).mul_const (beta false)
  have hu := (wallU_deriv t).mul_const (beta true)
  apply (ht.add ((hw.sub hu).mul ((LateChord.Q_der t).pow 2))).congr_deriv
  simp only [core',Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem core_weighted_der {t : ℝ} (hq : 0 < Q t) :
    HasDerivAt (fun z => (Q z)^(Chart.m-1:ℝ)*core z)
      ((Q t)^(Chart.m-2:ℝ)*((Chart.m-1)*Q' t*core t + Q t*core' t)) t := by
  apply (((LateChord.Q_der t).rpow_const (p:=Chart.m-1) (Or.inl hq.ne')).mul
    (core_der t)).congr_deriv
  rw [show Chart.m-1-1=Chart.m-2 by ring,powers₁ hq]
  ring

theorem integral_der {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun z => ∫ t in 0..z, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem E0_der {t : ℝ} (hq : 0 < Q t) :
    HasDerivAt E0 ((Q t)^(Chart.m-2:ℝ)*((Chart.m-1)*Q' t*core t + Q t*core' t) +
      P true (B true (X true t)) * (Data.c:ℝ) - P false (B false (X false t)) * (Data.e:ℝ)) t := by
  have h (i : Bool) : Continuous (fun s => P i (B i s)) := (P_cont i).comp (B_cont i)
  have hu := (integral_der (h true) (wallU t)).comp t (wallU_deriv t)
  have hw := (integral_der (h false) (wallW t)).comp t (wallW_deriv t)
  apply ((core_weighted_der hq).add (hu.sub hw)).congr_deriv
  rw [add_sub_assoc]
  rfl

#print axioms E0_der
end
end LowChord

