import Quartic75.Low.LOMidAxis
import Quartic75.Low.LOMidIntegral

/-! # Uniform bounds for the U mass and its contribution to the slope -/
namespace LowChord.Mid
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F L R : ℝ}

private lemma split_at {f : ℝ → ℝ} (hc : Continuous f) (a b c : ℝ) :
    (∫ s in a..c, f s) = (∫ s in a..b, f s) + (∫ s in b..c, f s) :=
  (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
    (hc.intervalIntegrable b c)).symm

private lemma u_value (hF : Real.exp F ≤ 116/1000) (hl : -2/100 ≤ L ∧ L ≤ 0)
    (hr : 90/100 ≤ R ∧ R ≤ 936/1000) :
    0 ≤ (∫ s in L..R, D true F s) ∧ (∫ s in L..R, D true F s) ≤ 3 := by
  have hd := Ds_cont true F
  have h1 := enclosure hd (show L ≤ 75/100 by linarith only [hl.2])
    (fun s hs => d_first F ⟨hl.1.trans hs.1,hs.2⟩)
  have h2 := enclosure hd (show (75/100:ℝ) ≤ 85/100 by norm_num) (fun s hs => d_second F hs)
  have h3 := enclosure hd (show (85/100:ℝ) ≤ 90/100 by norm_num) (fun s hs => d_third hF hs)
  have h4 := enclosure hd hr.1 (fun s hs => d_last F ⟨hs.1,hs.2.trans hr.2⟩)
  rw [split_at hd L (75/100) R,split_at hd (75/100) (85/100) R,
    split_at hd (85/100) (90/100) R]
  constructor
  · linarith only [h1.1,h2.1,h3.1,h4.1,hl.1,hr.2]
  · linarith only [h1.2,h2.2,h3.2,h4.2,hl.1,hr.2]

/-- The approximation by the reference density holds up to 0.92.
    Beyond that cutoff only the width and a uniform bound are used. -/
private lemma u_slope (hF : Real.exp F ≤ 116/1000) (hl : -2/100 ≤ L ∧ L ≤ 0)
    (hr : 90/100 ≤ R ∧ R ≤ 936/1000) :
    |(∫ s in L..R, A true F s) - (∫ s in L..R, D true F s)| ≤ 1 := by
  have ha := As_cont true F
  have hd := Ds_cont true F
  rcases le_total R (92/100) with hh|hh
  · have h := difference ha hd (show L ≤ R by linarith only [hl.2,hr.1])
      (fun s hs => ad_first hF ⟨hl.1.trans hs.1,hs.2.trans hh⟩)
    exact h.trans (by linarith only [hl.1,hh])
  · have h1 := difference ha hd (show L ≤ 92/100 by linarith only [hl.2])
      (fun s hs => ad_first hF ⟨hl.1.trans hs.1,hs.2⟩)
    have h2 := difference ha hd hh
      (fun s hs => ad_last F ⟨le_trans (by norm_num) hs.1,hs.2.trans hr.2⟩)
    rw [split_at ha L (92/100) R,split_at hd L (92/100) R,abs_le]
    constructor
    · linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,hl.1,hr.2]
    · linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2,hl.1,hr.2]

theorem u_bound (hF : Real.exp F ≤ 116/1000) (hl : -2/100 ≤ L ∧ L ≤ 0)
    (hr : 90/100 ≤ R ∧ R ≤ 936/1000) :
    0 ≤ (∫ s in L..R, D true F s) ∧ (∫ s in L..R, D true F s) ≤ 3 ∧
    |(∫ s in L..R, A true F s) - (∫ s in L..R, D true F s)| ≤ 1 :=
  ⟨(u_value hF hl hr).1,(u_value hF hl hr).2,u_slope hF hl hr⟩

end
end LowChord.Mid
