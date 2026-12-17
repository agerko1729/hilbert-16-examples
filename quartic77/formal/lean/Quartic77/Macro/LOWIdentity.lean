import Quartic77.Macro.LOWData
import Quartic77.Macro.LOAxis

/-! # Exact W slope as a positive combination of two derivatives -/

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

lemma Z_ratio (F s : ℝ) : Z₀ F s = B₀ s*ratio F s := by
  unfold ratio
  field_simp [(bp s).ne']

lemma k_ratio (F s : ℝ) : k₀ F s = p*B₀ s*(ratio F s-1) := by
  rw [keq,Z_ratio]
  ring

lemma den_ratio (F s : ℝ) : p*Z₀ F s + m*k₀ F s = p*B₀ s*J (ratio F s) := by
  rw [Z_ratio,k_ratio,J]
  ring

lemma Pr {z : ℝ} (hz : 0 < z) : P false z = z^m*(a₀/z + b₀+c₀*z) := by
  rw [P,Real.rpow_sub_one hz.ne',c₀]
  field_simp
  ring

lemma Dformula (F s : ℝ) :
    p*B₀ s * D false F s = a₀/B₀ s*U (ratio F s)+
      (b₀+c₀*B₀ s)*V (ratio F s)+c₀*B₀ s := by
  have hb := bp s
  have hp := pp
  have hr : 0 < ratio F s := lt_trans zero_lt_one (ratio_gt F s)
  have hd := sub_pos.mpr (ratio_gt F s)
  rw [D, ←weight_eq false F s, Pr (Z_pos ..),Pr hb,Z_ratio,k_ratio,
    Real.mul_rpow hb.le hr.le,U,V]
  field_simp
  ring

lemma Aformula (F s : ℝ) :
    p*B₀ s * A false F s = a₀/B₀ s * ((m-1)/(ratio F s * J (ratio F s))) +
      (b₀+c₀*B₀ s)*(m/J (ratio F s)) + c₀*B₀ s := by
  have hb := bp s
  have hp := pp
  have hr : 0 < ratio F s := lt_trans zero_lt_one (ratio_gt F s)
  have hj := Jpos (ratio_gt F s)
  rw [A,den_ratio,Z_ratio,Hor]
  field_simp
  unfold J
  ring

lemma gap_eq (F s : ℝ) :
    p*B₀ s*gap F s = a₀/B₀ s*S (ratio F s)+(b₀+c₀*B₀ s)*T (ratio F s) := by
  rw [gap,mul_sub,Dformula,Aformula,S,T]
  ring

lemma gap_pos (F s : ℝ) : 0 ≤ gap F s := by
  have ha := ap
  have hb := bpos
  have hc := cp
  have hx := bp s
  have hS := Spos (ratio_gt F s)
  have hT := Tpos (ratio_gt F s)
  apply nonneg_of_mul_nonneg_right _ (mul_pos pp hx)
  rw [gap_eq]
  positivity

lemma ratio_der (F s : ℝ) : HasDerivAt (ratio F)
    (-(2*δ*(m+1)*s/(p*B₀ s))*ratio F s*(ratio F s-1)/J (ratio F s)) s := by
  apply ((Zs_der false F s).div (B_der false s) (bp s).ne').congr_deriv
  have hp := pp
  have hx := bp s
  have hj := Jpos (ratio_gt F s)
  rw [den_ratio,Z_ratio]
  field_simp
  unfold J
  ring

def track (a b F s : ℝ) := a*U (ratio F s) + b*V (ratio F s)
def rate (a b F s : ℝ) :=
  2*δ*(m+1)*s/(p*B₀ s)*(a*S (ratio F s)+b*T (ratio F s))

lemma track_der (a b F s : ℝ) : HasDerivAt (track a b F) (rate a b F s) s := by
  have h := ratio_gt F s
  have hz := ratio_der F s
  apply ((((Uder h).comp s hz).const_mul a).add (((Vder h).comp s hz).const_mul b)).congr_deriv
  unfold rate
  have hj := Jpos h
  have hv := sub_pos.mpr h
  have hr : 0 < ratio F s := lt_trans zero_lt_one h
  field_simp

lemma rate_eq (F s : ℝ) :
    rate (a₀/B₀ s) (b₀+c₀*B₀ s) F s = 2*δ*(m+1)*s*gap F s := by
  rw [rate,←gap_eq]
  field_simp [pp.ne',(bp s).ne']

lemma rate_mono {a b c d : ℝ} (hs : 0 ≤ s) (ha : a ≤ c) (hb : b ≤ d) :
    rate a b F s ≤ rate c d F s := by
  have hδ := dp
  have hp := pp
  have hx := bp s
  have hm := Chart.m_pos
  have hS := Spos (ratio_gt F s)
  have hT := Tpos (ratio_gt F s)
  unfold rate
  gcongr

lemma gap_up (F s : ℝ) :
    gap F s ≤ (p*(a₀+b₀*Z₀ F s+c₀*(Z₀ F s)^2)/k₀ F s + a₀/Z₀ F s) /
      (p*Z₀ F s+m*k₀ F s) := by
  have ha := ap
  have hb := bpos
  have hc := cp
  have hx := bp s
  have hz := Z_pos false F s
  have hk := k_pos false F s
  have hp := pp
  have hm := Chart.m_pos
  have hd := den_pos false F s
  have hD : D false F s ≤ (a₀/Z₀ F s+b₀+c₀*Z₀ F s)/k₀ F s := by
    unfold D
    rw [←weight_eq false F s,Pr hz,Pr hx]
    calc
      _ ≤ (Z₀ F s)^m*(a₀/Z₀ F s+b₀+c₀*Z₀ F s)/((Z₀ F s)^m*k₀ F s) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by field_simp
  unfold gap
  refine (sub_le_sub_right hD _).trans ?_
  rw [A,Hor]
  calc
    _ = (p*(a₀+b₀*Z₀ F s+c₀*(Z₀ F s)^2)/k₀ F s + a₀/Z₀ F s-c₀*Z₀ F s) /
      (p*Z₀ F s+m*k₀ F s) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hc.le hz.le)) hd.le

end
end Low77.West
