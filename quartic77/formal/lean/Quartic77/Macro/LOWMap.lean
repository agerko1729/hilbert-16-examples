import Quartic77.Macro.LOWIntegral

/-! # A change of variable for the W mass on a positive half interval -/

namespace Low77.West
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m
local notation "p" => C false
local notation "δ" => d false
local notation "a₀" => a false
local notation "b₀" => b false
local notation "B₀" => B false
local notation "Z₀" => Z false
local notation "k₀" => k false
variable {s F : ℝ}

def rad (F s : ℝ) := (p*Z₀ F s-p+1)/δ
def w (F s : ℝ) := Real.sqrt (rad F s)
def corr (F s : ℝ) := A false F s*(1-s/w F s)

lemma rad_eq (F s : ℝ) : rad F s = s^2+k₀ F s/δ := by
  unfold rad
  field_simp [dp.ne']
  linarith only [conic false F s]

lemma rad_pos (F s : ℝ) : 0 < rad F s := by
  rw [rad_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (k_pos ..) dp)

lemma wp (F s : ℝ) : 0 < w F s := Real.sqrt_pos.mpr (rad_pos ..)
lemma wsq (F s : ℝ) : (w F s)^2 = rad F s := Real.sq_sqrt (rad_pos ..).le

lemma sw (F s : ℝ) : s ≤ w F s := by
  have hp := wp F s
  have he := wsq F s
  rw [rad_eq] at he
  nlinarith only [hp,he,div_pos (k_pos false F s) dp]

lemma Bw (F s : ℝ) : B₀ (w F s) = Z₀ F s := by
  rw [B_eq,wsq,rad]
  field_simp [pp.ne',dp.ne']
  ring

lemma w_le {v : ℝ} (hv : 0 ≤ v) (h : Z₀ F s ≤ B₀ v) : w F s ≤ v := by
  rw [←Bw F s,B_eq,B_eq,div_le_div_iff_of_pos_right pp] at h
  have he : δ*(w F s)^2 ≤ δ*v^2 := by linarith only [h]
  exact (sq_le_sq₀ (wp F s).le hv).mp (le_of_mul_le_mul_left he dp)

lemma le_w {v : ℝ} (hv : 0 ≤ v) (h : B₀ v ≤ Z₀ F s) : v ≤ w F s := by
  rw [←Bw F s,B_eq,B_eq,div_le_div_iff_of_pos_right pp] at h
  have he : δ*v^2 ≤ δ*(w F s)^2 := by linarith only [h]
  exact (sq_le_sq₀ hv (wp F s).le).mp (le_of_mul_le_mul_left he dp)

lemma wder (F s : ℝ) : HasDerivAt (w F) (s/w F s * (p*Z₀ F s/(p*Z₀ F s+m*k₀ F s))) s := by
  have hz := (((((Zs_der false F s).const_mul p).sub_const p).add_const 1).div_const δ)
  apply (hz.sqrt (rad_pos F s).ne').congr_deriv
  change _ / (2*w F s) = _
  have hw := wp F s
  have hd := dp
  have hp := pp
  have hm := Chart.m_pos
  have hk := k_pos false F s
  have hh := Z_pos false F s
  field_simp

lemma wc (F : ℝ) : Continuous (w F) :=
  continuous_iff_continuousAt.mpr (fun s => (wder F s).continuousAt)

lemma corr_cont (F : ℝ) : Continuous (corr F) :=
  (As_cont false F).mul (continuous_const.sub (continuous_id.div (wc F) (fun s => (wp F s).ne')))

lemma corr_pos (F s : ℝ) : 0 ≤ corr F s :=
  mul_nonneg (Apos F s).le (sub_nonneg.mpr ((div_le_one (wp F s)).mpr (sw F s)))

lemma map_der (F s : ℝ) : HasDerivAt (fun t => ∫ u in w F 0..w F t, Mid.W₀ u)
    (A false F s - corr F s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (w_cont.intervalIntegrable (w F 0) (w F s)) w_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    w_cont.continuousAt
  apply (h.comp s (wder F s)).congr_deriv
  rw [Mid.W₀,Mid.density,Bw,corr,A]
  have hp := pp
  have hw := wp F s
  have hm := Chart.m_pos
  have hk := k_pos false F s
  have hz := Z_pos false F s
  field_simp
  ring

lemma integrate (F r : ℝ) : (∫ s in 0..r, D false F s) =
    (∫ v in w F 0..w F r, Mid.W₀ v) + (∫ s in 0..r, corr F s) + (∫ s in 0..r, gap F s) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=r) (fun s _ => map_der F s)
    (((As_cont false F).sub (corr_cont F)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_sub ((As_cont false F).intervalIntegrable _ _)
      ((corr_cont F).intervalIntegrable _ _)] at h
  unfold gap
  rw [intervalIntegral.integral_sub ((Ds_cont false F).intervalIntegrable _ _)
    ((As_cont false F).intervalIntegrable _ _)]
  linarith only [h]

lemma corr_bound (hs : 0 ≤ s) :
    corr F s ≤ H false (Z₀ F s)/(m*Z₀ F s*δ*(w F s)^2) := by
  have hw := wp F s
  have hz := Z_pos false F s
  have hk := k_pos false F s
  have hm := Chart.m_pos
  have hp := pp
  have hd := dp
  have hh := Hpos hz
  have hc : 1 - s/w F s ≤ k₀ F s/(δ*(w F s)^2) := by
    rw [←div_div,le_div_iff₀ (sq_pos_of_pos hw)]
    have he := wsq F s
    rw [rad_eq] at he
    have hi : (1-s/w F s)*(w F s)^2 = (w F s)^2-s*w F s := by field_simp
    rw [hi]
    linarith only [he,mul_le_mul_of_nonneg_left (sw F s) hs]
  calc
    _ ≤ A false F s * (k₀ F s/(δ*(w F s)^2)) := mul_le_mul_of_nonneg_left hc (Apos F s).le
    _ ≤ (H false (Z₀ F s)/(Z₀ F s*(m*k₀ F s))) * (k₀ F s/(δ*(w F s)^2)) := by
      unfold A
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg hp.le hz.le)
    _ = _ := by field_simp

end
end Low77.West
