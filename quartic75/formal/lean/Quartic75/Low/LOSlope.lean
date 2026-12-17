import Quartic75.Low.LOValue

/-!
# Uniform simplicity on all four low central windows

The common wall primitive cancels when the value formula is
substituted into the derivative formula.
-/
namespace LowChord
open Quartic75
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

private def gap (F : ℝ) := axisMass D false F - axisMass A false F

private theorem gap_bound (w : WallBounds) (h : Window F) :
    gap F - 21 - ref F ≤ deriv test F/Chart.m ∧
      deriv test F/Chart.m ≤ gap F - 16 - ref F := by
  rw [h.good.slope_eq,mul_div_cancel_left₀ _ Chart.m_pos.ne',
    h.good.value,diff_mass_D,diff_mass_A]
  have hu := abs_le.mp h.u_bound.2.2
  have hs := w.slope h
  unfold gap
  constructor <;> linarith only [hu.1,hu.2,hs.1,hs.2]

private theorem up (h : 1 ≤ deriv test F/Chart.m) : 1 < |deriv test F| := by
  rw [le_div_iff₀ Chart.m_pos,one_mul] at h
  linarith only [h,Chart.m_bounds.1,le_abs_self (deriv test F)]

private theorem down (h : deriv test F/Chart.m ≤ -1) : 1 < |deriv test F| := by
  rw [div_le_iff₀ Chart.m_pos,neg_one_mul] at h
  linarith only [h,Chart.m_bounds.1,neg_le_abs (deriv test F)]

theorem bracket0 (w : WallBounds) (g : SmallRef) : Bracket 0 := by
  refine ⟨(signs0 w g).1,(signs0 w g).2,?_⟩
  intro F hl hr
  have hf := window_of_interval hl hr
  change 11/100 ≤ Real.exp F at hl
  change Real.exp F ≤ 11413/10^5 at hr
  have hg : gap F ≤ 14 := West.gap_high (window_w hf) hl hr
  have hs := abs_le.mp (g (F:=F) (by linarith only [hl]))
  exact down (by linarith only [hg,hs.1,(gap_bound w hf).2])

theorem bracket1 (w : WallBounds) (g : SmallRef) : Bracket 1 := by
  refine ⟨(signs1 w g).1,(signs1 w g).2,?_⟩
  intro F hl hr
  have hf := window_of_interval hl hr
  change 36/1000 ≤ Real.exp F at hl
  change Real.exp F ≤ 44/1000 at hr
  have hg : 27 ≤ gap F := West.gap_mid (window_w hf) hl hr
  have hs := abs_le.mp (g (F:=F) (by linarith only [hl]))
  exact up (by linarith only [hg,hs.2,(gap_bound w hf).1])

theorem bracket2 (w : WallBounds) (g : SmallRef) : Bracket 2 := by
  refine ⟨(signs2 w g).1,(signs2 w g).2,?_⟩
  intro F hl hr
  have hf := window_of_interval hl hr
  change 22/10000 ≤ Real.exp F at hl
  change Real.exp F ≤ 29/10000 at hr
  have hw := abs_le.mp (hf.w_bound (by linarith only [hr])).2
  have hg : gap F ≤ 1 := by unfold gap;linarith only [hw.1]
  have hs := abs_le.mp (g (F:=F) (by linarith only [hl]))
  exact down (by linarith only [hg,hs.1,(gap_bound w hf).2])

theorem bracket3 (w : WallBounds) (g : RefBounds) : Bracket 3 := by
  refine ⟨(signs3 w g).1,(signs3 w g).2,?_⟩
  intro F hl hr
  have hf := window_of_interval hl hr
  change Real.exp F ≤ 1546/10^25 at hr
  have hw := abs_le.mp (hf.w_bound (by linarith only [hr])).2
  have hg : -1 ≤ gap F := by unfold gap;linarith only [hw.2]
  exact up (by linarith only [hg,g.slope hr,(gap_bound w hf).1])

theorem brackets (w : WallBounds) (g : RefBounds) (j : Fin 4) : Bracket j := by
  fin_cases j
  · exact bracket0 w g.small
  · exact bracket1 w g.small
  · exact bracket2 w g.small
  · exact bracket3 w g

theorem first_three (w : WallBounds) (g : SmallRef) (j : Fin 3) : Bracket j.castSucc := by
  fin_cases j
  · exact bracket0 w g
  · exact bracket1 w g
  · exact bracket2 w g

#print axioms brackets
end
end LowChord

