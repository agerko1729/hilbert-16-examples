import Quartic75.Exterior.ARRoot
import Quartic75.Low.LOMidConsts
import Quartic75.Low.LOArctan

/-! # An elementary comparison integral on the outer annular branch -/
namespace RingChord.Outer
noncomputable section
open Quartic75 Real Set
open LowChord.Mid.Prim (scale scale_pos scale_sq scale_bound small approx poly appr)
set_option autoImplicit false
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
variable {x L R : ℝ}

def base (s : ℝ) := 1/(p-1+(q-p)*s^2)
def primitive (s : ℝ) := arctan (scale*s)/((p-1)*scale)
theorem base_pos (s : ℝ) : 0 < p-1+(q-p)*s^2 := by
  have h : p ≤ q := by linarith only [LowChord.Mid.p_range.2,LowChord.Mid.q_range.1]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg s),LowChord.Mid.p_range.1]
theorem base_cont : Continuous base := continuous_const.div
  (continuous_const.add (continuous_const.mul (continuous_id.pow 2))) (fun s => (base_pos s).ne')
private theorem p_one : 0 < p-1 := by linarith only [LowChord.Mid.p_range.1]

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

private theorem angle (hx : 234/100 ≤ x) (hy : x ≤ 239/100) :
    1165/1000 ≤ arctan x ∧ arctan x ≤ 1176/1000 := by
  have ht := abs_le.mp (approx (x:=2) (by norm_num) (.inl le_rfl))
  norm_num [appr,poly] at ht
  have he (s : ℝ) (hs : 0 < s) : arctan s = arctan 2 + arctan ((s-2)/(1+s*2)) := by
    have h := arctan_add (show s*(-2)<1 by linarith only [hs])
    rw [arctan_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg] at h
    linarith only [h]
  have hl := arctan_strictMono.monotone hx
  have hu := arctan_strictMono.monotone hy
  rw [he (234/100) (by norm_num)] at hl
  rw [he (239/100) (by norm_num)] at hu
  have ha := abs_le.mp (small (x:=((234/100)-2)/(1+(234/100)*2)) (by norm_num))
  have hb := abs_le.mp (small (x:=((239/100)-2)/(1+(239/100)*2)) (by norm_num))
  norm_num [poly] at ha hb hl hu
  constructor <;> linarith only [hl,hu,ht.1,ht.2,ha.1,hb.2]

private theorem high (hx : 62/5 ≤ x) (hy : x ≤ 64/5) :
    1489/1000 ≤ arctan x ∧ arctan x ≤ 1494/1000 := by
  have hl := arctan_strictMono.monotone hx
  have hu := arctan_strictMono.monotone hy
  have a := abs_le.mp (approx (x:=62/5) (by norm_num) (.inr (by norm_num)))
  have b := abs_le.mp (approx (x:=64/5) (by norm_num) (.inr (by norm_num)))
  norm_num [appr,poly] at a b
  constructor <;> linarith only [a.1,b.2,hl,hu]

theorem integral (hl : -60/100 ≤ L) (hl' : L ≤ -59/100) (hr : 111/1000 ≤ R) (hr' : R ≤ 113/1000) :
    486/100 ≤ (∫ s in L..R, base s) ∧ (∫ s in L..R, base s) ≤ 492/100 := by
  have h : (∫ s in L..R, base s) = primitive R - primitive L :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (base_cont.intervalIntegrable _ _)
  rw [h,primitive,primitive,show scale*L=-(scale*(-L)) by ring,arctan_neg,← sub_div,sub_neg_eq_add]
  have hd := mul_pos p_one scale_pos
  have h₁ := scale_bound.lower
  have h₂ := scale_bound.upper
  have ha := angle (x:=scale*R)
    (by linarith only [mul_le_mul_of_nonneg_left hr scale_pos.le,h₁])
    (by linarith only [mul_le_mul_of_nonneg_left hr' scale_pos.le,h₂])
  have hb := high (x:=scale*(-L))
    (by linarith only [mul_le_mul_of_nonneg_left hl' scale_pos.le,h₁])
    (by linarith only [mul_le_mul_of_nonneg_left hl scale_pos.le,h₂])
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [ha.1,hb.1,h₂,mul_le_mul_of_nonneg_right LowChord.Mid.p_range.2 scale_pos.le]
  · apply (div_le_iff₀ hd).mpr
    linarith only [ha.2,hb.2,h₁,mul_le_mul_of_nonneg_right LowChord.Mid.p_range.1 scale_pos.le]
end
end RingChord.Outer
