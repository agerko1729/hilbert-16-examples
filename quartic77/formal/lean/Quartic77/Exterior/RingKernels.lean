import Quartic77.Exterior.Sharp
import Quartic75.Low.LOArctan
import Quartic77.LogCheck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Comparison integrals on the outer level -/

namespace Ring77.Outer
open Real Set MeasureTheory
open Peak77 (p q p_sharp q_sharp)
open LowChord.Mid.Prim (approx appr poly)
noncomputable section
set_option autoImplicit false
variable {x L R : ℝ}

private theorem p_one : 0 < p-1 := by linarith only [p_sharp.1]
private theorem delta : 0 < q-p := by linarith only [q_sharp.1,p_sharp.2]

def scale := Real.sqrt ((q-p)/(p-1))
theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr (div_pos delta p_one)
theorem scale_sq : scale^2 = (q-p)/(p-1) := Real.sq_sqrt (div_pos delta p_one).le
theorem scale_bound : 2677948/100000 ≤ scale ∧ scale ≤ 2677951/100000 := by
  have h : (2677948/100000)^2 ≤ scale^2 := by
    rw [scale_sq,le_div_iff₀ p_one]
    linarith only [q_sharp.1,p_sharp.2]
  have k : scale^2 ≤ (2677951/100000)^2 := by
    rw [scale_sq,div_le_iff₀ p_one]
    linarith only [q_sharp.2,p_sharp.1]
  constructor <;> nlinarith only [h,k,scale_pos]

def base (s : ℝ) := 1/(p-1+(q-p)*s^2)
def primitive (s : ℝ) := arctan (scale*s)/((p-1)*scale)
theorem base_pos (s : ℝ) : 0 < p-1+(q-p)*s^2 :=
  add_pos_of_pos_of_nonneg p_one (mul_nonneg delta.le (sq_nonneg _))
theorem base_cont : Continuous base := continuous_const.div
  (continuous_const.add (continuous_const.mul (continuous_id.pow 2))) (fun s => (base_pos s).ne')

private theorem der (s : ℝ) : HasDerivAt primitive (base s) s := by
  have h := ((hasDerivAt_arctan (scale*s)).comp s ((hasDerivAt_id' s).const_mul scale)).div_const ((p-1)*scale)
  apply h.congr_deriv
  unfold base
  simp only [mul_one]
  have he : (p-1)*(1+(scale*s)^2)=p-1+(q-p)*s^2 := by
    rw [mul_pow,scale_sq]
    field_simp [p_one.ne']
  rw [← he]
  field_simp [scale_pos.ne',p_one.ne']

theorem integral_eq (L R : ℝ) : (∫ s in L..R, base s) =
    (arctan (scale*R)+arctan (scale*(-L)))/((p-1)*scale) := by
  have h : (∫ s in L..R, base s) = primitive R - primitive L :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (base_cont.intervalIntegrable _ _)
  rw [h,primitive,primitive,mul_neg,arctan_neg,sub_eq_add_neg,←neg_div,←add_div]

theorem integral_bound (L R : ℝ) : (∫ s in L..R, base s) ≤ 12 := by
  rw [integral_eq,div_le_iff₀ (mul_pos p_one scale_pos)]
  linarith only [Real.arctan_lt_pi_div_two (scale*R),Real.arctan_lt_pi_div_two (scale*(-L)),
    Real.pi_lt_four,scale_bound.1,mul_le_mul_of_nonneg_right p_sharp.1 scale_pos.le]

private theorem angle (hx : 1912/1000 ≤ x) (hy : x ≤ 1913/1000) :
    10888/10000 ≤ arctan x ∧ arctan x ≤ 10892/10000 := by
  have hl := arctan_strictMono.monotone hx
  have hu := arctan_strictMono.monotone hy
  have a := abs_le.mp (approx (x:=1912/1000) (by norm_num) (.inl (by norm_num)))
  have b := abs_le.mp (approx (x:=1913/1000) (by norm_num) (.inl (by norm_num)))
  norm_num [appr,poly] at a b
  constructor <;> linarith only [a.1,b.2,hl,hu]

private theorem high (hx : 16124/1000 ≤ x) (hy : x ≤ 16125/1000) :
    15088/10000 ≤ arctan x ∧ arctan x ≤ 15089/10000 := by
  have hl := arctan_strictMono.monotone hx
  have hu := arctan_strictMono.monotone hy
  have a := abs_le.mp (approx (x:=16124/1000) (by norm_num) (.inr (by norm_num)))
  have b := abs_le.mp (approx (x:=16125/1000) (by norm_num) (.inr (by norm_num)))
  norm_num [appr,poly] at a b
  constructor <;> linarith only [a.1,b.2,hl,hu]

theorem integral_small (hl : -60213/10^5 ≤ L) (hl' : L ≤ -60212/10^5)
    (hr : 71404/10^6 ≤ R) (hr' : R ≤ 71407/10^6) :
    7338/1000 ≤ (∫ s in L..R, base s) ∧ (∫ s in L..R, base s) ≤ 7342/1000 := by
  rw [integral_eq]
  have hd := mul_pos p_one scale_pos
  have h₁ := scale_bound.1
  have h₂ := scale_bound.2
  have ha := angle (x:=scale*R)
    (by linarith only [mul_le_mul_of_nonneg_left hr scale_pos.le,h₁])
    (by linarith only [mul_le_mul_of_nonneg_left hr' scale_pos.le,h₂])
  have hb := high (x:=scale*(-L))
    (by linarith only [mul_le_mul_of_nonneg_left hl' scale_pos.le,h₁])
    (by linarith only [mul_le_mul_of_nonneg_left hl scale_pos.le,h₂])
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [ha.1,hb.1,h₂,mul_le_mul_of_nonneg_right p_sharp.2 scale_pos.le]
  · apply (div_le_iff₀ hd).mpr
    linarith only [ha.2,hb.2,h₁,mul_le_mul_of_nonneg_right p_sharp.1 scale_pos.le]

def kernel (s : ℝ) := 1/(1-s^2)
def potential (s : ℝ) := (Real.log (1+s)-Real.log (1-s))/2

theorem kernel_cont : ContinuousOn kernel (Ioo (-1) 1) :=
  continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
    (fun x h => by nlinarith only [h.1,h.2])

theorem potential_der {s : ℝ} (h : s ∈ Ioo (-1) 1) : HasDerivAt potential (kernel s) s := by
  have h1 : 1+s ≠ 0 := by linarith only [h.1]
  have h2 : 1-s ≠ 0 := by linarith only [h.2]
  have h3 : 1-s^2 ≠ 0 := by nlinarith only [h.1,h.2]
  have hd := hasDerivAt_id' s
  apply ((((hd.const_add 1).log h1).sub ((hd.const_sub 1).log h2)).div_const 2).congr_deriv
  unfold kernel
  field_simp
  ring

theorem kernel_bound (ha : -81/100 ≤ L) (hb : R ≤ 998/1000) (hc : L ≤ R) :
    (∫ s in L..R, kernel s) ≤ 6 := by
  have hsub : uIcc L R ⊆ Ioo (-1) 1 := by
    rw [uIcc_of_le hc]
    intro x hx
    constructor <;> linarith only [ha,hb,hx.1,hx.2]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => potential_der (hsub hx)) (kernel_cont.mono hsub).intervalIntegrable
  rw [h,potential,potential]
  have hl := (show Low77.LogOK 19 200 100 (-2) 1 1 by decide +kernel).bounds
    (x:=1+L) (by push_cast; constructor <;> linarith only [ha,hb,hc])
  have hr := (show Low77.LogOK 2 2000 1000 (-7) 1 1 by decide +kernel).bounds
    (x:=1-R) (by push_cast; constructor <;> linarith only [ha,hb,hc])
  push_cast at hl hr
  linarith only [hl.1,hr.1,hb,ha,
    Real.log_le_sub_one_of_pos (show 0 < 1+R by linarith only [ha,hc]),
    Real.log_le_sub_one_of_pos (show 0 < 1-L by linarith only [hb,hc])]

end
end Ring77.Outer
