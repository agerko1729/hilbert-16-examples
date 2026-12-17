import Quartic75.Exterior.PEEllipseAxis

/-! # The difference of peak contributions on the reference ellipse -/
namespace PeakEarly
noncomputable section
open Quartic75 Set MeasureTheory
set_option autoImplicit false

private theorem end_eq (j : Bool) :
    A^(Chart.m-1:ℝ)*EllipseRef.ep j = -eu (epX j)
      - Center75.sgn j*(∫ z in A..Q (epX j), eU z)
      + Center75.sgn j*(∫ z in L..Q (epX j), eW z) := by
  have hA := EllipseRef.A_pos
  have hq := EllipseRef.epX_Q_pos j
  rw [EllipseRef.ep_eq_raw,Ellipse.axisU,Ellipse.axisW]
  unfold EllipseRef.eu eu
  rw [Real.div_rpow hq.le hA.le,Real.div_rpow zero_le_one hA.le,Real.one_rpow,
    ← mul_assoc,Real.rpow_sub_one hA.ne',div_mul_cancel₀ _ hA.ne']
  field_simp [(Real.rpow_pos_of_pos hA Chart.m).ne']

theorem ellipse_eq : S (epX false) = Sp+A^(Chart.m-1:ℝ)*EllipseRef.reference := by
  rw [EllipseRef.reference,mul_sub,end_eq true,end_eq false]
  unfold S Sp Yp
  simp only [Center75.sgn,Bool.false_eq_true,if_false,if_true]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (eU_cont.intervalIntegrable (μ:=volume) L (Q (epX true)))
    (eU_cont.intervalIntegrable (μ:=volume) (Q (epX true)) A)
  rw [← h,intervalIntegral.integral_symm (Q (epX true)) A,
    intervalIntegral.integral_symm (Q (epX false)) A]
  ring

#print axioms ellipse_eq
end
end PeakEarly
