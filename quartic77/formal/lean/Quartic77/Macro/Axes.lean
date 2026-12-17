import Quartic77.Macro.Density
import Quartic77.Exterior.WallBoxes

/-! # The projected axes in a strip around the ellipse -/
namespace Low77.Mid
open Quartic77.Fixed Low77.Bounds Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {u v : ℝ}

theorem w_minus (hu : |u-epX false| ≤ 1/10^12) :
    308690/10^6 ≤ -X false u ∧ -X false u ≤ 308692/10^6 := by
  have h := (XF false (stripF hu)).range (-308692) (-308690) (10^6) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem w_plus (hv : |v-epX true| ≤ 1/10^12) :
    62254/10^6 ≤ X false v ∧ X false v ≤ 62255/10^6 := by
  have h := (XF false (stripF hv)).range 62254 62255 (10^6) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem u_minus (hu : |u-epX false| ≤ 1/10^12) :
    -17/10^3 ≤ X true u ∧ X true u ≤ 0 := by
  have h := (XF true (stripF hu)).range (-17) 0 (10^3) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem u_plus (hv : |v-epX true| ≤ 1/10^12) :
    97304/10^5 ≤ X true v ∧ X true v ≤ 97305/10^5 := by
  have h := (XF true (stripF hv)).range 97304 97305 (10^5) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem p_range : 1013216/10^6 ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ 1013217/10^6 := by
  have h := pF.range 1013216 1013217 (10^6) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem q_range : 10491530/10^6 ≤ (Data.q:ℝ) ∧ (Data.q:ℝ) ≤ 10491531/10^6 := by
  have h := qF.range 10491530 10491531 (10^6) (by decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem d_pos : 0 < d false := by
  change 0 < (Data.q:ℝ)-Data.p
  linarith only [p_range.2,q_range.1]

theorem B_down (h : |u| ≤ v) : B true v ≤ B true u := by
  have hn : d true ≤ 0 := neg_nonpos.mpr d_pos.le
  have hp := pow_le_pow_left₀ (abs_nonneg u) h 2
  rw [sq_abs] at hp
  rw [B_eq,B_eq]
  exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonpos_left hp hn) _)
    (C_pos true).le

theorem B_top (u : ℝ) : B true u ≤ 1 := by
  rw [B_eq,div_le_iff₀ (C_pos true)]
  have hn : d true ≤ 0 := neg_nonpos.mpr d_pos.le
  linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg u)]

theorem B_low (u : ℝ) : 13/1000 ≤ B false u := by
  rw [B_eq,le_div_iff₀ (C_pos false)]
  have hp : 1013216/10^6 ≤ C false := p_range.1
  linarith only [mul_nonneg d_pos.le (sq_nonneg u),hp]

theorem B_first : 25/100 ≤ B true (85/100) := by
  rw [B_eq,le_div_iff₀ (C_pos true)]
  change 25/100*(Data.q:ℝ) ≤ (Data.q:ℝ)-1 + -((Data.q:ℝ)-Data.p)*(85/100)^2
  linarith only [p_range.1,q_range.1]

theorem B_second : 105/1000 ≤ B true (94/100) := by
  rw [B_eq,le_div_iff₀ (C_pos true)]
  change 105/1000*(Data.q:ℝ) ≤ (Data.q:ℝ)-1 + -((Data.q:ℝ)-Data.p)*(94/100)^2
  linarith only [p_range.1,q_range.1]

theorem B_end : 4929/100000 ≤ B true (97305/10^5) := by
  rw [B_eq,le_div_iff₀ (C_pos true)]
  change 4929/100000*(Data.q:ℝ) ≤ (Data.q:ℝ)-1 + -((Data.q:ℝ)-Data.p)*(97305/10^5)^2
  linarith only [p_range.1,q_range.1]

theorem U_poly {z : ℝ} (hl : 0 ≤ z) (hr : z ≤ 1) : |H true z| ≤ 34 := by
  have h₁ := ((mF.sub oneF).mul a3F).range 31 32 1 (by decide +kernel)
  have h₂ := (mF.mul a4F).range (-70) (-69) 1 (by decide +kernel)
  have h₃ := ((mF.add (threeF.div twoF (by decide +kernel))).mul a5F).range
    38 39 1 (by decide +kernel)
  push_cast at h₁ h₂ h₃
  rw [H_eq,abs_le]
  change -34 ≤ (Chart.m-1)*(Data.a3:ℝ) + Chart.m*(Data.a4:ℝ)*z +
      (Chart.m+3/2)*(Data.a5:ℝ)*z^2 ∧ (Chart.m-1)*(Data.a3:ℝ) +
      Chart.m*(Data.a4:ℝ)*z + (Chart.m+3/2)*(Data.a5:ℝ)*z^2 ≤ 34
  constructor
  · linarith only [h₁.1,mul_le_mul_of_nonneg_right h₂.1 hl,
       mul_le_mul_of_nonneg_right h₃.1 (sq_nonneg z),sq_nonneg (1-z),hl]
  · linarith only [h₁.2,mul_le_mul_of_nonneg_right h₂.2 hl,
       mul_le_mul_of_nonneg_right h₃.2 (sq_nonneg z),mul_nonneg hl (sub_nonneg.mpr hr), hl]

theorem U_bound {l s : ℝ} (hl : 0 < l) (hs : l ≤ B true s) :
    |U₀ s| ≤ 34/(10*l^2) := by
  have hp := hl.trans_le hs
  have hc : 10 ≤ C true := by change 10 ≤ (Data.q:ℝ); linarith only [q_range.1]
  rw [U₀,density,abs_div,abs_of_pos (mul_pos (C_pos true) (sq_pos_of_pos hp))]
  exact div_le_div₀ (by norm_num) (U_poly hp.le (B_top s)) (by positivity)
    (mul_le_mul hc (pow_le_pow_left₀ hl.le hs 2) (sq_nonneg l) (C_pos true).le)

theorem U_int (hu : -17/10^3 ≤ u) (hv : v ≤ 97305/10^5) (h : u ≤ v) :
    IntervalIntegrable U₀ volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  intro s hs
  have hp := B_end.trans (B_down (u:=s) (abs_le.mpr
    ⟨by linarith only [hu,hs.1], hs.2.trans hv⟩))
  have hz : 0 < B true s := lt_of_lt_of_le (by norm_num) hp
  exact (((H_cont true).comp (B_cont true)).continuousAt.div
    (continuous_const.mul ((B_cont true).pow 2)).continuousAt
    (mul_ne_zero (C_pos true).ne' (pow_ne_zero _ hz.ne'))).continuousWithinAt

theorem integral_bound {f : ℝ → ℝ} {M : ℝ} (ho : u ≤ v)
    (hn : ∀ s ∈ Icc u v, |f s| ≤ M) :
    |∫ s in u..v, f s| ≤ M*(v-u) := by
  have hh : uIoc u v ⊆ Icc u v := by rw [uIoc_of_le ho]; exact Ioc_subset_Icc_self
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    (fun s hs => hn s (hh hs))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho)] using hu

theorem u_mass (hu : |u-epX false| ≤ 1/10^12) (hv : |v-epX true| ≤ 1/10^12) :
    |∫ s in X true u..X true v, U₀ s| ≤ 190 := by
  obtain ⟨ul,ur⟩ := u_minus hu
  obtain ⟨vl,vr⟩ := u_plus hv
  have o₁ : X true u ≤ 85/100 := by linarith only [ur]
  have o₂ : (85/100:ℝ) ≤ 94/100 := by norm_num
  have o₃ : 94/100 ≤ X true v := by linarith only [vl]
  have h₁ := integral_bound (M:=60) (f:=U₀) o₁ (fun s hs =>
    (U_bound (by norm_num) (B_first.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1,ul],hs.2⟩)))).trans (by norm_num))
  have h₂ := integral_bound (M:=340) (f:=U₀) o₂ (fun s hs =>
    (U_bound (by norm_num) (B_second.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1],hs.2⟩)))).trans (by norm_num))
  have h₃ := integral_bound (M:=1500) (f:=U₀) o₃ (fun s hs =>
    (U_bound (by norm_num) (B_end.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1],hs.2.trans vr⟩)))).trans (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (U_int ul (by norm_num) (o₁.trans o₂)) (U_int (by norm_num) vr o₃),
      ← intervalIntegral.integral_add_adjacent_intervals
        (U_int ul (by norm_num) o₁) (U_int (by norm_num) (by norm_num) o₂)]
  exact (Cap77.Geom.plus (Cap77.Geom.plus h₁ h₂) h₃).trans (by linarith only [ul,vr])

end
end Low77.Mid
