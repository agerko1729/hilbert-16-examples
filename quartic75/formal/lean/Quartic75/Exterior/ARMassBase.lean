import Quartic75.Exterior.ARPoints
import Quartic75.Exterior.ARAxis
import Quartic75.Exterior.AROuter
import Quartic75.Exterior.ARMean

/-! # Integration and comparison on the interval between contacts -/
namespace RingChord
open Set MeasureTheory Quartic75
noncomputable section
set_option autoImplicit false
variable {F L R : ℝ}
namespace Estimates
theorem enclosure {f : ℝ → ℝ} {lo hi : ℝ} (hc : ContinuousOn f (Icc L R)) (ho : L ≤ R)
    (h : ∀ s ∈ Icc L R, lo ≤ f s ∧ f s ≤ hi) :
    (R-L)*lo ≤ (∫ s in L..R, f s) ∧ (∫ s in L..R, f s) ≤ (R-L)*hi := by
  have hh : IntervalIntegrable f volume L R := hc.intervalIntegrable_of_Icc ho
  have hl := intervalIntegral.integral_mono_on ho intervalIntegrable_const hh
    (fun s hs => (h s hs).1)
  have hu := intervalIntegral.integral_mono_on ho hh intervalIntegrable_const
    (fun s hs => (h s hs).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  exact ⟨hl,hu⟩

theorem difference {f g : ℝ → ℝ} {M : ℝ} (hf : ContinuousOn f (Icc L R)) (hg : ContinuousOn g (Icc L R))
    (ho : L ≤ R) (h : ∀ s ∈ Icc L R, |f s-g s| ≤ M) :
    |(∫ s in L..R, f s) - (∫ s in L..R, g s)| ≤ M*(R-L) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc ho) (hg.intervalIntegrable_of_Icc ho)]
  have hh : uIoc L R ⊆ Icc L R := by rw [uIoc_of_le ho]; exact Ioc_subset_Icc_self
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => f s-g s)
    (fun s hs => h s (hh hs))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho)] using hu


variable {b i : Bool} (hf : F ∈ band)
include hf
theorem z_cont : ContinuousOn (Z b i F) (interval b i F) := by
  intro s hs
  have hc := (axis b i hf hs).1.smooth.continuousAt
  have hd : ContinuousAt (fun t => (F,t)) s := by fun_prop
  exact (hc.comp (f:=fun t => (F,t)) hd).continuousWithinAt

theorem a_cont : ContinuousOn (A b i F) (interval b i F) := by
  have hz := z_cont (b:=b) (i:=i) hf
  have hk : ContinuousOn (k b i F) (interval b i F) := by
    have hl := hz.log (fun s hs => (axis b i hf hs).1.pos.ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_const.sub hl))
  have ht : ContinuousOn (fun s => H i (Z b i F s)) (interval b i F) :=
    (LowChord.H_cont i).comp_continuousOn hz
  refine ht.div (hz.mul ((continuousOn_const.mul hz).sub (continuousOn_const.mul hk))) ?_
  intro s hs
  have he := (axis b i hf hs).1
  exact mul_ne_zero he.pos.ne' he.nonzero

theorem d_cont : ContinuousOn (D i F) (interval true i F) :=
  (((LowChord.P_cont i).comp (LowChord.B_cont i)).continuousOn.sub
    ((LowChord.P_cont i).comp_continuousOn (z_cont hf))).div_const _

theorem outer_cont : ContinuousOn (outer i F) (interval false i F) :=
  ((LowChord.P_cont i).comp_continuousOn (z_cont hf)).div_const _

theorem scaled_cont (u i : Bool) : ContinuousOn (Outer.scaled u i F) (interval false i F) := by
  cases u
  · exact continuousOn_const.mul (outer_cont hf)
  · exact continuousOn_const.mul ((a_cont hf).add (outer_cont hf))

omit hf in
theorem scaled_v : mass false (Outer.scaled false) F=Real.exp F*mass false outer F := by
  simp only [mass,axisMass,Outer.scaled,Bool.false_eq_true,↓reduceIte,intervalIntegral.integral_const_mul]
  ring

theorem scaled_d : mass false (Outer.scaled true) F =
    Chart.m*Real.exp F*(mass false (A false) F + mass false outer F) := by
  have ha (i : Bool) : IntervalIntegrable (A false i F) volume (X i (x false false F)) (X i (x false true F)) :=
    (a_cont hf).intervalIntegrable_of_Icc (interval_order false i hf).le
  have hb (i : Bool) : IntervalIntegrable (outer i F) volume (X i (x false false F)) (X i (x false true F)) :=
    (outer_cont hf).intervalIntegrable_of_Icc (interval_order false i hf).le
  simp only [mass,axisMass,Outer.scaled,↓reduceIte,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ha true) (hb true),intervalIntegral.integral_add (ha false) (hb false)]
  ring
end Estimates
end
end RingChord
