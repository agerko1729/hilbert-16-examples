import Quartic77.Exterior.RingArc
import Quartic77.Macro.LOReference
import Quartic77.Exterior.WallApprox

/- Adapted from Quartic75.Exterior ARValue. -/

/-! # The reference value on the ellipse and the two regular mass corrections -/
namespace Ring77
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem mass_int (b i : Bool) (hf : F ∈ band) :
    IntervalIntegrable (fun s => P i (Z b i F s)) volume (X i (x b false F)) (X i (x b true F)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (interval_order b i hf).le]
  intro s hs
  exact ((Low77.P_cont i).continuousAt.comp
    ((axis b i hf hs).1.smooth.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

private theorem axis_D_eq (i : Bool) (hf : F ∈ band) :
    axisMass true D i F =
      ((∫ s in 0..X i (x true true F), P i (B i s)) -
       (∫ s in 0..X i (x true false F), P i (B i s)) -
        axisMass true (fun i f s => P i (Z true i f s)) i F) / weight F := by
  have hB : Continuous (fun s => P i (B i s)) := (Low77.P_cont i).comp (Low77.B_cont i)
  have hl : IntervalIntegrable (fun s => P i (B i s)) volume 0 (X i (x true false F)) :=
    hB.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun s => P i (B i s)) volume (X i (x true false F)) (X i (x true true F)) :=
    hB.intervalIntegrable _ _
  have he := intervalIntegral.integral_add_adjacent_intervals hl hb
  unfold axisMass D
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub hb (mass_int true i hf),← he]
  ring

theorem inner_eq (hf : F ∈ band) :
    -E true F / weight F = -ref F + shift true F - shift false F + mass true D F := by
  unfold ref shift
  rw [Low77.endpoint_reference true,Low77.endpoint_reference false]
  unfold EllipseRef77.reference E0 E diff mass Low77.mass
  rw [axis_D_eq true hf,axis_D_eq false hf]
  ring

theorem outer_eq (hf : F ∈ band) : E false F / weight F =
    diff false (fun s => core s / (Q s * (-K s))) F + mass false outer F := by
  have he (j : Bool) : (Q (x false j F))^(Chart.m-1:ℝ)*core (x false j F)/weight F =
      core (x false j F) / (Q (x false j F) * (-K (x false j F))) := by
    have h := hit false j hf
    rw [← h.power,Real.rpow_sub_one h.pos.ne']
    field_simp [h.pos.ne',h.neg.ne,(Real.rpow_pos_of_pos h.pos Chart.m).ne']
  have ha (i : Bool) : axisMass false outer i F =
      axisMass false (fun i f s => P i (Z false i f s)) i F / weight F := by
    unfold axisMass outer
    rw [intervalIntegral.integral_div]
  unfold E diff mass
  rw [ha true,ha false]
  linear_combination he true - he false



end
end Ring77
