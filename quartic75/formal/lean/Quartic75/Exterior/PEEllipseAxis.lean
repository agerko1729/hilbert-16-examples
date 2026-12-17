import Quartic75.Exterior.PEData
import Quartic75.Low.RCFormula
import Quartic75.Low.LOEndBase
import Quartic75.Low.LOPower

/-! # Change of variables on the axes of the reference ellipse -/
namespace PeakEarly
noncomputable section
open Quartic75 Set MeasureTheory
set_option autoImplicit false

theorem eU_cont : Continuous eU := by
  have hr : 0 ≤ Chart.m-2 := by linarith only [Chart.m_bounds.1]
  unfold eU H₂ Dyadic.ChordForm.H ue
  fun_prop (disch := positivity)

theorem eW_cont : Continuous eW := by
  have hr : 0 ≤ Chart.m-2 := by linarith only [Chart.m_bounds.1]
  unfold eW H₁ Dyadic.ChordForm.H we
  fun_prop (disch := positivity)

namespace Ellipse
open LowChord (X)
open EllipseRef (zu zw)

theorem ue_zu (s : ℝ) : ue (zu s) = |s| := by
  rw [ue,← Real.sqrt_sq_eq_abs]
  congr 1
  unfold zu EllipseRef.A q
  field_simp [Dyadic.ChordForm.delta_pos.ne',show (Data.q:ℝ) ≠ 0 by linarith only [Chart.q_bounds.1]]
  ring

theorem we_zw (s : ℝ) : we (zw s) = |s| := by
  rw [we,← Real.sqrt_sq_eq_abs]
  congr 1
  unfold zw EllipseRef.L p
  field_simp [Dyadic.ChordForm.delta_pos.ne',show (Data.p:ℝ) ≠ 0 by linarith only [Chart.p_bounds.1]]
  ring

theorem x_left (i : Bool) : X i (epX false) < 0 := by
  have h := LowChord.Bounds.XF i (LowChord.Bounds.EF false)
  have hu := h.range (-1000) (-1) 1000 (by cases i <;> decide +kernel)
  exact lt_of_le_of_lt hu.2 (by norm_num)

theorem x_right (i : Bool) : 0 < X i (epX true) := by
  have h := LowChord.Bounds.XF i (LowChord.Bounds.EF true)
  have hu := h.range 1 1000 1000 (by cases i <;> decide +kernel)
  exact lt_of_lt_of_le (by norm_num) hu.1

private theorem sign (i j : Bool) {t : ℝ} (ht : t ∈ uIcc 0 (X i (epX j))) :
    t = Center75.sgn j * |t| := by
  cases j
  · rw [uIcc_of_ge (x_left i).le] at ht
    simp [Center75.sgn,abs_of_nonpos ht.2]
  · rw [uIcc_of_le (x_right i).le] at ht
    simp [Center75.sgn,abs_of_nonneg ht.1]

private def row (i : Bool) := if i then eU else eW

private theorem row_cont (i : Bool) : Continuous (row i) := by
  cases i
  · exact eW_cont
  · exact eU_cont

private theorem row_axis (i : Bool) (s : ℝ) :
    row i (LowChord.B i s) = (LowChord.B i s)^(Chart.m-2:ℝ)*LowChord.H i (LowChord.B i s)*|s| := by
  cases i <;> simp only [row,LowChord.B,LowChord.H,Bool.false_eq_true,if_false,if_true,
    eU,eW,ue_zu,we_zw]

private theorem axis (i j : Bool) :
    (∫ s in (0:ℝ)..X i (epX j), EllipseRef.raw (LowChord.B i) (LowChord.H i) s) =
      Center75.sgn j * ∫ z in LowChord.B i 0..LowChord.B i (X i (epX j)), row i z := by
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun s _ => LowChord.B_der i s)
    (show ContinuousOn (fun s => 2*LowChord.d i*s/LowChord.C i) (uIcc 0 (X i (epX j))) by fun_prop)
    (row_cont i).continuousOn,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [EllipseRef.raw,Function.comp_apply,(LowChord.B_der i s).deriv,row_axis]
  linear_combination ((LowChord.B i s)^(Chart.m-2:ℝ)*LowChord.H i (LowChord.B i s)*
    (2*LowChord.d i*s/LowChord.C i)) * (sign i j hs)

theorem axisU (j : Bool) :
    (∫ s in (0:ℝ)..wallU (epX j), EllipseRef.raw zu H₂ s) =
      Center75.sgn j * ∫ z in A..Q (epX j), eU z := by
  have he := axis true j
  simp only [X,LowChord.B,LowChord.H,row,if_true,← (EllipseRef.epX_Q j).1,
    show zu 0 = A by simp [zu]] at he
  exact he

theorem axisW (j : Bool) :
    (∫ s in (0:ℝ)..wallW (epX j), EllipseRef.raw zw H₁ s) =
      Center75.sgn j * ∫ z in L..Q (epX j), eW z := by
  have he := axis false j
  simp only [X,LowChord.B,LowChord.H,row,Bool.false_eq_true,if_false,← (EllipseRef.epX_Q j).2,
    show zw 0 = L by simp [zw]] at he
  exact he

end Ellipse
end
end PeakEarly
