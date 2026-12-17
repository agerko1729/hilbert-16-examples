import Quartic75.Low.LOMidSmall
import Quartic75.Low.LOMidQuad

/-! # Pointwise bounds on the U axis -/
namespace LowChord.Mid
open Set Quartic75
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}

private lemma attenuated {f z r : ℝ} (ha : 0 ≤ f ∧ f ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hz : r ≤ z) :
    -(1/10) ≤ f*density true z ∧ f*density true z ≤ 46/100*(1/r-1)^2 + 1/10 := by
  have hl := mul_le_mul_of_nonneg_left (density_lower (hr.trans_le hz)) ha.1
  have hu := mul_le_mul_of_nonneg_left (density_upper hr hr' hz) ha.1
  exact ⟨by linarith only [hl,ha.2],hu.trans (mul_le_of_le_one_left (by positivity) ha.2)⟩

private lemma d_u_size {r v : ℝ} (F : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : r ≤ B true s) (hv : 46/100*(1/r-1)^2 + 1/10 ≤ v) :
    -(1/10) ≤ D true F s ∧ D true F s ≤ v := by
  have hb := hr.trans_le hs
  obtain ⟨y,hy,he⟩ := D_mean F hb
  rw [he]
  have h := attenuated (mean_range (hb.trans hy.1) hy.2.le) hr hr' (hs.trans hy.1.le)
  exact ⟨h.1,h.2.trans hv⟩

theorem d_first (F : ℝ) (hs : s ∈ Icc (-2/100:ℝ) (75/100)) :
    -(1/10) ≤ D true F s ∧ D true F s ≤ 12/10 := by
  apply d_u_size (r:=40/100) F (by norm_num) (by norm_num) _ (by norm_num)
  nlinarith only [hs.1,hs.2,(b_range_u s).1]

theorem d_second (F : ℝ) (hs : s ∈ Icc (75/100:ℝ) (85/100)) :
    -(1/10) ≤ D true F s ∧ D true F s ≤ 45/10 := by
  apply d_u_size (r:=25/100) F (by norm_num) (by norm_num) _ (by norm_num)
  nlinarith only [hs.1,hs.2,(b_range_u s).1]

theorem d_third (hF : Real.exp F ≤ 116/1000) (hs : s ∈ Icc (85/100:ℝ) (90/100)) :
    25/10 ≤ D true F s ∧ D true F s ≤ 12 := by
  have h1 : 17/100 ≤ B true s := by nlinarith only [hs.1,hs.2,(b_range_u s).1]
  have h2 : B true s ≤ 27/100 := by nlinarith only [hs.1,(b_range_u s).2]
  have hp := density_positive (lt_of_lt_of_le (by norm_num) h1) h2
  have hh := D_approx (i:=true) (F:=F) (s:=s) (by linarith only [h1]) (by linarith only [h1,hF])
  refine ⟨by linarith only [hp,(abs_le.mp hh).1],?_⟩
  exact (d_u_size (v:=12) F (by norm_num) (by norm_num) h1 (by norm_num)).2

private lemma last_b (hs : s ∈ Icc (90/100:ℝ) (936/1000)) : 115/1000 ≤ B true s := by
  nlinarith only [hs.1,hs.2,(b_range_u s).1]

theorem d_last (F : ℝ) (hs : s ∈ Icc (90/100:ℝ) (936/1000)) :
    -(1/10) ≤ D true F s ∧ D true F s ≤ 28 :=
  d_u_size F (by norm_num) (by norm_num) (last_b hs) (by norm_num)

theorem ad_last (F : ℝ) (hs : s ∈ Icc (90/100:ℝ) (936/1000)) :
    |A true F s - D true F s| ≤ 29 := by
  have hh := attenuated (atten_range true F s) (by norm_num) (by norm_num)
    ((last_b hs).trans (b_lt_z true F s).le)
  rw [← A_atten] at hh
  obtain ⟨hl,hu⟩ := d_last F hs
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

theorem ad_first (hF : Real.exp F ≤ 116/1000) (hs : s ∈ Icc (-2/100:ℝ) (92/100)) :
    |A true F s - D true F s| ≤ 2/100 := by
  have h : 14/100 ≤ B true s := by nlinarith only [hs.1,hs.2,(b_range_u s).1]
  exact AD_small (by linarith only [h]) (by linarith only [h,hF])

end
end LowChord.Mid
