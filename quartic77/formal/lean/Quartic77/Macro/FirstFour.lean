import Quartic77.Macro.Bottom
import Quartic77.Macro.LOWBounds
import Quartic77.Macro.LogBounds

/-! # The first four macroscopic brackets on the two central components -/
namespace Low77
open Quartic77.Fixed Set
noncomputable section
variable {F : ℝ}

def f3 := Real.log (14/1000)
def g3 := Real.log (18/1000)
def f4 := Real.log (44/1000)
def g4 := Real.log (485/10000)

theorem exp_f3 : Real.exp f3 = 14/1000 := Real.exp_log (by norm_num)
theorem exp_g3 : Real.exp g3 = 18/1000 := Real.exp_log (by norm_num)
theorem exp_f4 : Real.exp f4 = 44/1000 := Real.exp_log (by norm_num)
theorem exp_g4 : Real.exp g4 = 485/10000 := Real.exp_log (by norm_num)
theorem f3_left : -5 < f3 := by unfold f3; linarith only [log14]
theorem third_width : f3 < g3 := Real.log_lt_log (by norm_num) (by norm_num)
theorem next_width : g3 < f4 := Real.log_lt_log (by norm_num) (by norm_num)
theorem fourth_width : f4 < g4 := Real.log_lt_log (by norm_num) (by norm_num)
theorem g4_right : g4 ≤ -9/10 := by linarith only [Real.add_one_le_exp g4,exp_g4]

private theorem low34 (hl : f3 ≤ F) (hr : F ≤ g4) : Low F :=
  low_of (by linarith only [f3_left,hl]) ((Real.exp_le_exp.mpr hr).trans_eq exp_g4)

theorem third : HeightPair f3 g3 := by
  have low (F : ℝ) (h : F ∈ Icc f3 g3) := low34 h.1 (h.2.trans (next_width.trans fourth_width).le)
  refine HeightPair.up third_width (fun F h => (low F h).good) ?_ ?_ ?_
  · have h := low _ ⟨le_rfl,third_width.le⟩
    have hl : -(45/10:ℝ) ≤ f3 := log14
    linarith only [(abs_le.mp h.value_band).2,West.at14 h exp_f3,ref_neg f3,hl]
  · have h := low _ ⟨third_width.le,le_rfl⟩
    have hr : g3 ≤ -4 := log18
    have he := ref_small (F:=g3) (by linarith only [f3_left,third_width])
    linarith only [(abs_le.mp h.value_band).1,West.at18 h exp_g3,he,hr]
  · intro F h _
    have hp := low F h
    have hd := West.gap_mid hp (exp_f3.symm.trans_le (Real.exp_le_exp.mpr h.1))
      ((Real.exp_le_exp.mpr h.2).trans_eq exp_g3)
    linarith only [hp.slope_band.1,ref_neg F,hd]

theorem fourth : HeightPair f4 g4 := by
  have low (F : ℝ) (h : F ∈ Icc f4 g4) := low34 ((third_width.trans next_width).le.trans h.1) h.2
  have ha : -10 ≤ f4 := by linarith only [f3_left,third_width,next_width]
  refine HeightPair.down fourth_width (fun F h => (low F h).good) ?_ ?_ ?_
  · have h := low _ ⟨le_rfl,fourth_width.le⟩
    have hl : f4 ≤ -(31/10) := log44
    linarith only [(abs_le.mp h.value_band).1,West.at44 h exp_f4,ref_small ha,hl]
  · have h := low _ ⟨fourth_width.le,le_rfl⟩
    have hr : -(3027/1000:ℝ) ≤ g4 := log485
    linarith only [(abs_le.mp h.value_band).2,West.at485 h exp_g4,ref_neg g4,hr]
  · intro F h _
    have hp := low F h
    have hd := West.gap_high hp (exp_f4.symm.trans_le (Real.exp_le_exp.mpr h.1))
    linarith only [hp.slope_band.2,ref_small (ha.trans h.1),hd]

theorem first_four :
    ∃ s : Center77.SignedWindows 4, ∀ i, Chart.T - g4 ≤ (s.window i).left := by
  let L : Fin 4 → ℝ := ![-30,-10,f3,f4]
  let R : Fin 4 → ℝ := ![-10,-5,g3,g4]
  have hp (i : Fin 4) : HeightPair (L i) (R i) := by
    fin_cases i
    · exact first
    · exact second
    · exact third
    · exact fourth
  obtain ⟨s,hs⟩ := HeightPair.signed hp (by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals simp [L,R]
    all_goals linarith only [f3_left,third_width,next_width])
  refine ⟨s,fun i => ?_⟩
  rw [hs]
  change Chart.T - g4 ≤ Chart.T - R i
  apply sub_le_sub_left
  fin_cases i <;> simp [R]
  all_goals linarith only [f3_left,third_width,next_width,fourth_width]

open Quartic75.Dynamics in
theorem twenty_eight_images :
    ∃ f : Bool × Fin 14 → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Center77.Region i.1 (f i) := by
  obtain ⟨s,h⟩ := first_four
  exact Center77.extendTen s (fun i => by linarith only [h i,g4_right,Center77.Shape.T_floor])

end
end Low77
