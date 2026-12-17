import Quartic75.Low.LOMidData
import Quartic75.Low.LOPower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Dimensionless differences for the W mass -/

namespace LowChord.West
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m

def V (z : ℝ) := (1-1/z^m)/(z-1)
def U (z : ℝ) := V z - 1/z
def J (z : ℝ) := z + m*(z-1)
def T (z : ℝ) := V z - m/J z
def S (z : ℝ) := U z - (m-1)/(z*J z)

variable {z : ℝ}

lemma mBounds : 735 ≤ m ∧ m ≤ 736 := by
  constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]

lemma Jpos (h : 1 < z) : 0 < J z := by
  unfold J
  have hz := sub_pos.mpr h
  have hm := Chart.m_pos
  positivity

lemma bern {n : ℝ} (hn : 1 ≤ n) (h : 1 < z) :
    n/(1+n*(z-1)) ≤ (1-1/z^n)/(z-1) := by
  have hz : 0 < z-1 := sub_pos.mpr h
  have hb := one_add_mul_self_le_rpow_one_add (by linarith only [hz] : -1 ≤ z-1) hn
  rw [show 1+(z-1) = z by ring] at hb
  have hd : 0 < 1+n*(z-1) := by positivity
  rw [le_div_iff₀ hz]
  calc
    _ = 1-1/(1+n*(z-1)) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le hd hb) _

lemma Tpos (h : 1 < z) : 0 ≤ T z := by
  have hm := Chart.m_pos
  have hz := sub_pos.mpr h
  unfold T
  rw [sub_nonneg]
  refine le_trans ?_ (bern (n:=m) (by linarith only [mBounds.1]) h)
  unfold J
  gcongr

lemma Spos (h : 1 < z) : 0 ≤ S z := by
  have hm : 1 ≤ m-1 := by linarith only [mBounds.1]
  have hz : 0 < z := by linarith only [h]
  have hd := sub_pos.mpr h
  unfold S
  rw [sub_nonneg]
  have he : U z = (1-1/z^(m-1:ℝ))/(z-1)/z := by
    unfold U V
    rw [Real.rpow_sub_one hz.ne']
    field_simp
    ring
  rw [he,mul_comm z,←div_div]
  apply div_le_div_of_nonneg_right _ hz.le
  refine le_trans ?_ (bern hm h)
  unfold J
  gcongr
  linarith

lemma UVbounds (h : 1 < z) : 0 ≤ U z ∧ U z ≤ V z ∧ V z ≤ m := by
  have hm : 1 ≤ m := by linarith only [mBounds.1]
  have hz : 0 < z := by linarith only [h]
  have hj := Jpos h
  have hd := sub_pos.mpr h
  refine ⟨?_,sub_le_self _ (by positivity),?_⟩
  · exact le_trans (div_nonneg (sub_nonneg.mpr hm) (by positivity)) (sub_nonneg.mp (Spos h))
  have hb := one_add_mul_self_le_rpow_one_add
    (by linarith only [one_div_pos.mpr hz] : -1 ≤ 1/z-1) hm
  rw [show 1+(1/z-1)=1/z by ring, Real.div_rpow (by norm_num) hz.le,Real.one_rpow] at hb
  unfold V
  rw [div_le_iff₀ hd]
  have he : 1 - 1/z ≤ z-1 := by
    rw [show 1-1/z=(z-1)/z by field_simp, div_le_iff₀ hz]
    nlinarith only [sq_nonneg (z-1)]
  linarith only [hb,mul_le_mul_of_nonneg_left he Chart.m_pos.le]

lemma Vupper (h : 1 < z) : V z ≤ 1/(z-1) := by
  unfold V
  have hz : 0 < z := by linarith only [h]
  have hd := sub_pos.mpr h
  gcongr
  exact sub_le_self _ (by positivity)

lemma Vder (h : 1 < z) : HasDerivAt V (-J z * T z / (z*(z-1))) z := by
  have hz : 0 < z := by linarith only [h]
  have hj := (Jpos h).ne'
  have hd := (sub_pos.mpr h).ne'
  have he := (hasDerivAt_id' z).rpow_const (p:=m) (Or.inl hz.ne')
  have hr : z^m ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  have hi := (hasDerivAt_const z (1:ℝ)).div he hr
  apply ((hi.const_sub 1).div ((hasDerivAt_id' z).sub_const 1) hd).congr_deriv
  simp only [Pi.div_apply,one_mul,zero_mul,zero_sub,mul_one,Real.rpow_sub_one hz.ne']
  unfold T V
  field_simp
  unfold J
  ring

lemma Uder (h : 1 < z) : HasDerivAt U (-J z * S z / (z*(z-1))) z := by
  have hz : 0 < z := by linarith only [h]
  have hj := (Jpos h).ne'
  have hd := (sub_pos.mpr h).ne'
  apply ((Vder h).sub ((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id' z) hz.ne')).congr_deriv
  unfold T S U
  field_simp
  unfold J
  ring

end
end LowChord.West
