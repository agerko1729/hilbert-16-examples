import Quartic75.Low.LOMidMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Comparison with the reference density when the height ratio is small -/
namespace LowChord.Mid
open Quartic75 Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {i : Bool} {F s : ℝ}

private lemma atten_error (hs : 2/100 ≤ B i s) (hk : k i F s ≤ 1/10^18) :
    |atten i F s - 1| ≤ 1/10^12 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (atten_range i F s).2)]
  have hp := den_pos i F s
  have hz : 2/100 ≤ C i*Z i F s :=
    (hs.trans (b_lt_z i F s).le).trans (le_mul_of_one_le_left (Z_pos ..).le (C_one i))
  have hu : Chart.m*k i F s ≤ 736*(1/10^18) :=
    mul_le_mul Chart.m_bounds.2.le hk (k_pos ..).le (by norm_num)
  have he : 1 - 1/10^12 ≤ atten i F s := (le_div_iff₀ hp).mpr (by linarith only [hu,hz])
  linarith only [he]

private lemma mean_error {u v : ℝ} (hl : 2/100 ≤ u) (hh : u ≤ v) (hk : v-u ≤ 1/10^18) :
    |(u/v)^Chart.m-1| ≤ 1/10^12 := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hl
  have hq := hp.trans_le hh
  have h0 : 1-1/10^15 ≤ u/v := (le_div_iff₀ hq).mpr (by linarith only [hl,hh,hk])
  have h1 := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ u/v-1 by linarith only [h0]) (show 1 ≤ Chart.m by linarith only [Chart.m_bounds.1])
  rw [show 1+(u/v-1)=u/v by ring] at h1
  rw [abs_of_nonpos (sub_nonpos.mpr (mean_range hp hh).2)]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 Chart.m_pos.le,Chart.m_bounds.2]

private lemma perturb {v u f : ℝ} (h1 : 2/100 ≤ u) (h2 : u ≤ v) (h3 : v-u ≤ 1/10^18)
    (h4 : |f-1| ≤ 1/10^12) :
    |f*density i v - density i u| ≤ 1/100 := by
  have hh := density_dist i (h1.trans h2) h1
  rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hh
  have hu := prod h4 (density_size i (h1.trans h2))
  rw [show f*density i v-density i u = (f-1)*density i v + (density i v-density i u) by ring]
  exact (plus hu hh).trans (by linarith only [h3])

theorem D_approx (hs : 2/100 ≤ B i s) (hr : Real.exp F ≤ 93/100 * B i s) :
    |D i F s - density i (B i s)| ≤ 1/100 := by
  obtain ⟨y,hy,he⟩ := D_mean F (lt_of_lt_of_le (by norm_num) hs)
  have h := (z_error i F s).trans (k_small hr)
  rw [he]
  exact perturb hs hy.1.le (by linarith only [h,hy.2])
    (mean_error (hs.trans hy.1.le) hy.2.le (by linarith only [h,hy.1]))

theorem A_approx (hs : 2/100 ≤ B i s) (hr : Real.exp F ≤ 93/100 * B i s) :
    |A i F s - density i (B i s)| ≤ 1/100 := by
  rw [A_atten]
  exact perturb hs (b_lt_z i F s).le ((z_error i F s).trans (k_small hr))
    (atten_error hs (k_small hr))

theorem AD_small (hs : 2/100 ≤ B i s) (hr : Real.exp F ≤ 93/100 * B i s) :
    |A i F s - D i F s| ≤ 2/100 := by
  have h := minus (A_approx hs hr) (D_approx hs hr)
  rwa [sub_sub_sub_cancel_right,show (1/100:ℝ) + 1/100 = 2/100 by norm_num] at h

end
end LowChord.Mid
