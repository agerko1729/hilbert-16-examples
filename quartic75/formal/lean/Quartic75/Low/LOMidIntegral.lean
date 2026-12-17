import Quartic75.Low.LOMidSmall
import Quartic75.Low.LOMidQuad

/-! # Estimates for integrated density differences -/
namespace LowChord.Mid
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F L R : ℝ}

theorem enclosure {f : ℝ → ℝ} {lo hi : ℝ} (hc : Continuous f) (ho : L ≤ R)
    (h : ∀ s ∈ Icc L R, lo ≤ f s ∧ f s ≤ hi) :
    (R-L)*lo ≤ (∫ s in L..R, f s) ∧ (∫ s in L..R, f s) ≤ (R-L)*hi := by
  have hh : IntervalIntegrable f volume L R := hc.intervalIntegrable _ _
  have hl := intervalIntegral.integral_mono_on ho intervalIntegrable_const hh
    (fun s hs => (h s hs).1)
  have hu := intervalIntegral.integral_mono_on ho hh intervalIntegrable_const
    (fun s hs => (h s hs).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  exact ⟨hl,hu⟩

theorem difference {f g : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hg : Continuous g)
    (ho : L ≤ R) (h : ∀ s ∈ Icc L R, |f s-g s| ≤ M) :
    |(∫ s in L..R, f s) - (∫ s in L..R, g s)| ≤ M*(R-L) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hh : uIoc L R ⊆ Icc L R := by rw [uIoc_of_le ho]; exact Ioc_subset_Icc_self
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => f s-g s)
    (fun s hs => h s (hh hs))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho)] using hu

theorem W₀_cont : Continuous W₀ := by
  have hh : ∀ s : ℝ, C false * (B false s)^2 ≠ 0 := fun s =>
    mul_ne_zero (C_pos false).ne' (pow_ne_zero _ (EllipseRef.zw_pos s).ne')
  exact ((H_cont false).comp (B_cont false)).div (continuous_const.mul ((B_cont false).pow 2)) hh

theorem w_bound (hF : Real.exp F ≤ 3/1000) (hl : -3/10 ≤ L) (hr : R ≤ 1/10) (ho : L ≤ R) :
    |(∫ s in L..R, D false F s) - (∫ s in L..R, W₀ s)| ≤ 1 ∧
    |(∫ s in L..R, A false F s) - (∫ s in L..R, D false F s)| ≤ 1 := by
  have hu (s : ℝ) : Real.exp F ≤ 93/100 * B false s := by linarith only [hF,b_lower_w s]
  have ha := difference (Ds_cont false F) W₀_cont ho
    (fun s _ => D_approx (b_lower_w s) (hu s))
  have hb := difference (As_cont false F) (Ds_cont false F) ho
    (fun s _ => AD_small (b_lower_w s) (hu s))
  exact ⟨ha.trans (by linarith only [hr,hl]),hb.trans (by linarith only [hr,hl])⟩

end
end LowChord.Mid
