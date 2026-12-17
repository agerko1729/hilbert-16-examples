import Quartic77.Macro.LOAxisBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Densities on the two axes and their small height estimates -/

namespace Low77.Mid
open Quartic77.Fixed Cap77.Geom Set
noncomputable section
set_option autoImplicit false

def density (i : Bool) (z : ℝ) := H i z / (C i * z^2)
def W₀ (s : ℝ) := density false (B false s)
def U₀ (s : ℝ) := density true (B true s)

theorem C_one (i : Bool) : 1 ≤ C i := by
  cases i
  · exact le_trans (by norm_num) Chart.p_bounds.1.le
  · exact le_trans (by norm_num) Chart.q_bounds.1.le

private theorem m_size : |Chart.m| ≤ 3000 := by rw [Chart.m_eq]; norm_num
private theorem m1 : |Chart.m-1| ≤ 3000 := by rw [Chart.m_eq]; norm_num
private theorem m2 : |Chart.m+3/2| ≤ 3000 := by rw [Chart.m_eq]; norm_num
private theorem a0_size : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
private theorem a1_size : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
private theorem a2_size : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
private theorem a3_size : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
private theorem a4_size : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
private theorem a5_size : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
variable {z v : ℝ}

def coeff0 (i : Bool) := (Chart.m-1)*a i / C i
def coeff1 (i : Bool) := Chart.m*b i / C i
def coeff2 (i : Bool) := (Chart.m+3/2)*c i / C i

theorem density_eq (i : Bool) (hz : 0 < z) :
    density i z = coeff0 i*(1/z)^2 + coeff1 i*(1/z) + coeff2 i := by
  rw [density,H_eq,coeff0,coeff1,coeff2]
  field_simp [hz.ne',(C_pos i).ne']

private lemma ratio (i : Bool) {t w : ℝ} (ht : |t| ≤ 3000) (hw : |w| ≤ 6) :
    |t*w/C i| ≤ 18000 := by
  rw [abs_div,abs_of_pos (C_pos i)]
  exact (div_le_self (abs_nonneg _) (C_one i)).trans ((prod ht hw).trans (by norm_num))

theorem c0_size (i : Bool) : |coeff0 i| ≤ 18000 := by
  apply ratio i m1
  cases i
  · exact a0_size
  · exact a3_size

theorem c1_size (i : Bool) : |coeff1 i| ≤ 18000 := by
  apply ratio i m_size
  cases i
  · exact a1_size
  · exact a4_size

theorem c2_size (i : Bool) : |coeff2 i| ≤ 18000 := by
  apply ratio i m2
  cases i
  · exact a2_size
  · exact a5_size

private lemma reciprocal (hz : 1/100 ≤ z) : |1/z| ≤ 100 := by
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  rw [abs_of_pos (one_div_pos.mpr hp),div_le_iff₀ hp]
  linarith only [hz]

theorem density_size (i : Bool) (hz : 1/100 ≤ z) : |density i z| ≤ 10^9 := by
  have hu := reciprocal hz
  rw [density_eq i (lt_of_lt_of_le (by norm_num) hz),pow_two]
  exact (plus (plus (prod (c0_size i) (prod hu hu)) (prod (c1_size i) hu))
    (c2_size i)).trans (by norm_num)

theorem density_dist (i : Bool) (hz : 1/100 ≤ z) (hv : 1/100 ≤ v) :
    |density i z - density i v| ≤ 10^11 * |z-v| := by
  have hzp : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hvp : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have he : density i z - density i v =
      (coeff0 i*(1/z+1/v) + coeff1 i)*(1/z)*(1/v)*(v-z) := by
    rw [density_eq i hzp,density_eq i hvp]
    field_simp
    ring
  have h1 := reciprocal hz
  have h2 := reciprocal hv
  have hu := prod (prod (plus (prod (c0_size i) (plus h1 h2)) (c1_size i)) h1) h2
  rw [he,abs_mul,abs_sub_comm v z]
  exact mul_le_mul_of_nonneg_right (hu.trans (by norm_num)) (abs_nonneg _)

variable {i : Bool} {F s : ℝ}

theorem b_lt_z (i : Bool) (F s : ℝ) : B i s < Z i F s := by
  rw [Z_eq]
  exact lt_add_of_pos_right _ (div_pos (k_pos ..) (C_pos i))

theorem z_error (i : Bool) (F s : ℝ) : Z i F s - B i s ≤ k i F s := by
  rw [Z_eq,add_sub_cancel_left]
  exact div_le_self (k_pos ..).le (C_one i)

theorem k_eq (i : Bool) (F s : ℝ) : k i F s = (Real.exp F / Z i F s)^Chart.m := by
  rw [Real.div_rpow (Real.exp_pos _).le (Z_pos ..).le,
    eq_div_iff (Real.rpow_pos_of_pos (Z_pos ..) _).ne',mul_comm,weight_eq,weight,← Real.exp_mul,mul_comm]

theorem k_small (hr : Real.exp F ≤ 985/1000 * B i s) : k i F s ≤ 1/10^17 := by
  have hz := Z_pos i F s
  have hu : Real.exp F / Z i F s ≤ 985/1000 :=
    (div_le_iff₀ hz).mpr (by linarith only [hr,b_lt_z i F s])
  rw [k_eq]
  calc
    _ ≤ (985/1000:ℝ)^Chart.m := Real.rpow_le_rpow (by positivity) hu Chart.m_pos.le
    _ ≤ (985/1000:ℝ)^(160*17:ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (le_trans (by norm_num) Chart.m_bounds.1.le)
    _ ≤ (1/10:ℝ)^17 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by norm_num

def atten (i : Bool) (F s : ℝ) := C i*Z i F s / (C i*Z i F s + Chart.m*k i F s)

theorem atten_range (i : Bool) (F s : ℝ) : 0 ≤ atten i F s ∧ atten i F s ≤ 1 :=
  ⟨(div_pos (mul_pos (C_pos i) (Z_pos ..)) (den_pos ..)).le,
    (div_le_one (den_pos ..)).mpr (le_add_of_nonneg_right (mul_pos Chart.m_pos (k_pos ..)).le)⟩

theorem A_atten (i : Bool) (F s : ℝ) : A i F s = atten i F s * density i (Z i F s) := by
  unfold A atten density
  field_simp [(Z_pos i F s).ne',(C_pos i).ne',(den_pos i F s).ne']

/-- Applying the mean value theorem before normalization gives a ratio of positive
    powers. The density is evaluated at an intermediate point between the two conics. -/
theorem D_mean (F : ℝ) (hb : 0 < B i s) :
    ∃ y ∈ Ioo (B i s) (Z i F s), D i F s = (y/Z i F s)^Chart.m * density i y := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (P i)
    (fun t => t^(Chart.m-2:ℝ)*H i t) (b_lt_z i F s)
    (P_cont i).continuousOn (fun _ h => P_der i (hb.trans h.1))
  refine ⟨y,hy,?_⟩
  have hp := hb.trans hy.1
  have hc : Z i F s - B i s = k i F s / C i := by rw [Z_eq,add_sub_cancel_left]
  rw [eq_div_iff (sub_pos.mpr (b_lt_z i F s)).ne',hc] at he
  rw [D,← he,← weight_eq i F s,Real.div_rpow hp.le (Z_pos ..).le,density,powers₂ hp]
  field_simp [hp.ne',(C_pos i).ne',(k_pos i F s).ne',(Real.rpow_pos_of_pos (Z_pos i F s) Chart.m).ne']

theorem mean_range {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    0 ≤ (u/v)^Chart.m ∧ (u/v)^Chart.m ≤ 1 := by
  have hp := div_pos hu (hu.trans_le hv)
  exact ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le
    ((div_le_one (hu.trans_le hv)).mpr hv) Chart.m_pos.le⟩

private lemma atten_error (hs : 1/100 ≤ B i s) (hk : k i F s ≤ 1/10^17) :
    |atten i F s - 1| ≤ 1/10^11 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (atten_range i F s).2)]
  have hp := den_pos i F s
  have hz : 1/100 ≤ C i*Z i F s :=
    (hs.trans (b_lt_z i F s).le).trans (le_mul_of_one_le_left (Z_pos ..).le (C_one i))
  have hu : Chart.m*k i F s ≤ 2790*(1/10^17) :=
    mul_le_mul Chart.m_bounds.2.le hk (k_pos ..).le (by norm_num)
  have he : 1 - 1/10^11 ≤ atten i F s := (le_div_iff₀ hp).mpr (by linarith only [hu,hz])
  linarith only [he]

private lemma mean_error {u v : ℝ} (hl : 1/100 ≤ u) (hh : u ≤ v) (hk : v-u ≤ 1/10^17) :
    |(u/v)^Chart.m-1| ≤ 1/10^11 := by
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hl
  have hq := hp.trans_le hh
  have h0 : 1-1/10^15 ≤ u/v := (le_div_iff₀ hq).mpr (by linarith only [hl,hh,hk])
  have h1 := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ u/v-1 by linarith only [h0]) (show 1 ≤ Chart.m by linarith only [Chart.m_bounds.1])
  rw [show 1+(u/v-1)=u/v by ring] at h1
  rw [abs_of_nonpos (sub_nonpos.mpr (mean_range hp hh).2)]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 Chart.m_pos.le,Chart.m_bounds.2]

private lemma perturb {v u f : ℝ} (h1 : 1/100 ≤ u) (h2 : u ≤ v) (h3 : v-u ≤ 1/10^17)
    (h4 : |f-1| ≤ 1/10^11) :
    |f*density i v - density i u| ≤ 1/10 := by
  have hh := density_dist i (h1.trans h2) h1
  rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hh
  have hu := prod h4 (density_size i (h1.trans h2))
  rw [show f*density i v-density i u = (f-1)*density i v + (density i v-density i u) by ring]
  exact (plus hu hh).trans (by linarith only [h3])

theorem D_approx (hs : 1/100 ≤ B i s) (hr : Real.exp F ≤ 985/1000 * B i s) :
    |D i F s - density i (B i s)| ≤ 1/10 := by
  obtain ⟨y,hy,he⟩ := D_mean F (lt_of_lt_of_le (by norm_num) hs)
  have h := (z_error i F s).trans (k_small hr)
  rw [he]
  exact perturb hs hy.1.le (by linarith only [h,hy.2])
    (mean_error (hs.trans hy.1.le) hy.2.le (by linarith only [h,hy.1]))

theorem A_approx (hs : 1/100 ≤ B i s) (hr : Real.exp F ≤ 985/1000 * B i s) :
    |A i F s - density i (B i s)| ≤ 1/10 := by
  rw [A_atten]
  exact perturb hs (b_lt_z i F s).le ((z_error i F s).trans (k_small hr))
    (atten_error hs (k_small hr))

theorem AD_small (hs : 1/100 ≤ B i s) (hr : Real.exp F ≤ 985/1000 * B i s) :
    |A i F s - D i F s| ≤ 2/10 := by
  have h := minus (A_approx hs hr) (D_approx hs hr)
  rwa [sub_sub_sub_cancel_right,show (1/10:ℝ) + 1/10 = 2/10 by norm_num] at h

end
end Low77.Mid
