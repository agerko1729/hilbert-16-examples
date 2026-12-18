import Quartic77.Upper.Low.Defect

/-! # Integrating on both sides of an axis turn -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (B C)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F x y s z : ℝ} {i b : Bool}

def route (i b : Bool) (s : ℝ) := B i 0 + sg b * (delta*s^2/C i)
def along (i b : Bool) (f : ℝ → ℝ) (s : ℝ) := f (route i b s)*rate i s

theorem route_B (i : Bool) (s : ℝ) : route i (!i) s = B i s := by
  rw [route,Low77.B_eq,Low77.B_eq]
  cases i <;> simp only [Bool.not_true,Bool.not_false,sg,Low77.d,Bool.false_eq_true,if_true,if_false] <;> ring

theorem route_U (s : ℝ) : route true false s = B true s := route_B true s
theorem route_W (s : ℝ) : route false true s = B false s := route_B false s

theorem route_under (s : ℝ) : route false false s = under s := by
  rw [under,←route_W s]
  unfold route;norm_num [sg];ring

theorem route_zero (i b : Bool) : route i b 0 = B i 0 := by simp [route]

theorem route_der (i b : Bool) (s : ℝ) :
    HasDerivAt (route i b) (sg b*rate i s) s := by
  apply ((((((hasDerivAt_id' s).pow 2).const_mul delta).div_const (C i)).const_mul (sg b)).const_add
    (B i 0)).congr_deriv
  unfold rate
  ring

theorem route_order (hs : s ∈ Icc 0 x) :
    route i b s ∈ uIcc (B i 0) (route i b x) := by
  have hv := mul_nonneg delta_pos.le (sq_nonneg s)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) delta_pos.le
  have ha := div_nonneg hv (Low77.C_pos i).le
  have hb := div_le_div_of_nonneg_right ht (Low77.C_pos i).le
  unfold route
  cases b
  · simp only [sg,Bool.false_eq_true,if_false,neg_one_mul]
    rw [uIcc_of_ge (by linarith only [ha,hb])]
    constructor <;>linarith only [ha,hb]
  · simp only [sg,if_true,one_mul]
    rw [uIcc_of_le (by linarith only [ha,hb])]
    constructor <;>linarith only [ha,hb]

theorem route_mem (hx : B i 0 ∈ Icc y z) (he : route i b x ∈ Icc y z) (hs : s ∈ Icc 0 x) :
    route i b s ∈ Icc y z :=
  ⟨(le_min hx.1 he.1).trans (route_order hs).1,(route_order hs).2.trans (max_le hx.2 he.2)⟩

theorem reaches (i : Bool) (z : ℝ) (h : 0 ≤ rad0 i z) : B i (radic i z) = z := by
  rw [Low77.B_eq,radic,Real.sq_sqrt h,rad_zero,Low77.B_eq]
  have hd : Low77.d i ≠ 0 := by cases i;exact delta_pos.ne';exact neg_ne_zero.mpr delta_pos.ne'
  have hc := (Low77.C_pos i).ne'
  field_simp
  ring

theorem rad0_pos (i : Bool) (hz : z ∈ Icc (B false 0) (B true 0)) : 0 ≤ rad0 i z := by
  rw [rad_zero]
  cases i
  · exact div_nonneg (mul_nonneg (Low77.C_pos _).le (sub_nonneg.mpr hz.1)) delta_pos.le
  · exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Low77.C_pos _).le (sub_nonpos.mpr hz.2))
      (neg_nonpos.mpr delta_pos.le)

theorem nearby.model (h : nearby b z) (i : Bool) : B i (radic i (Q z)) = Q z :=
  reaches i _ (rad0_pos i ⟨by linarith only [starts.2.2.2,h.Qrange.1],by linarith only [starts.1,h.Qrange.2]⟩)

theorem zero_pos (i : Bool) : 0 < B i 0 := by
  cases i
  · linarith only [starts.2.2.1]
  · linarith only [starts.1]

theorem follows (hp : 0 < route i b x) (hs : s ∈ Icc 0 x) : 0 < route i b s :=
  (lt_min (zero_pos _) hp).trans_le (route_order hs).1

theorem change_axis {f : ℝ → ℝ} (hf : ∀ z, 0 < z → ContinuousAt f z)
    (hx : 0 ≤ x) (hp : 0 < route i b x) :
    ContinuousOn (along i b f) (Icc 0 x) ∧
      sg b*(∫ s in 0..x, along i b f s) = ∫ z in B i 0..route i b x, f z := by
  have hc : Continuous (rate i) := by unfold rate;fun_prop
  constructor
  · intro s hs
    exact (((hf _ (follows hp hs)).comp (route_der i b s).continuousAt).mul hc.continuousAt).continuousWithinAt
  have hd : ContinuousOn f (route i b '' uIcc 0 x) := by
    rw [uIcc_of_le hx]
    rintro _ ⟨s,hs,rfl⟩
    exact (hf _ (follows hp hs)).continuousWithinAt
  have ht := intervalIntegral.integral_comp_mul_deriv' (fun u _ => route_der i b u)
    (continuous_const.mul hc).continuousOn hd
  rw [route_zero] at ht
  rw [←ht,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  unfold along
  dsimp only [Function.comp_apply]
  ring

theorem area {f : ℝ → ℝ} {h : ℝ} (hx : 0 ≤ x) (hc : ContinuousOn f (Icc 0 x))
    (hf : ∀ t ∈ Icc 0 x, |f t| ≤ h) : |∫ t in 0..x, f t| ≤ h*x := by
  have he := hc.intervalIntegrable_of_Icc (μ:=volume) hx
  have hu := intervalIntegral.integral_mono_on hx he intervalIntegrable_const
    (fun t ht => (abs_le.mp (hf t ht)).2)
  have hl := intervalIntegral.integral_mono_on hx intervalIntegrable_const he
    (fun t ht => (abs_le.mp (hf t ht)).1)
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hl hu
  rw [abs_le];constructor <;>linarith only [hl,hu]

end
end Lower77.Low
