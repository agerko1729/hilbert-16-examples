import Quartic75.Exterior.AROuter

/-! # Uniform bounds for the two factors in the scaled integrands -/
namespace RingChord.Outer
open Quartic75
open LowChord (a b c beta)
noncomputable section
set_option autoImplicit false
variable {z r : ℝ}

private theorem cast {x y v : ℚ} (h : x ≤ y ∧ y ≤ v) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ v := ⟨Rat.cast_le.mpr h.1,Rat.cast_le.mpr h.2⟩

private theorem a_w : 4889/10000 ≤ a false ∧ a false ≤ 489/1000 := by
  have h := cast Data.a0_bounds
  push_cast at h
  change _ ≤ (Data.a0:ℝ) ∧ (Data.a0:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

private theorem b_w : 0 ≤ b false ∧ b false ≤ 5 := by
  have h := cast Data.a1_bounds
  push_cast at h
  change _ ≤ (Data.a1:ℝ) ∧ (Data.a1:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

private theorem quad_range (i : Bool) (hz : 0 ≤ z) (hz' : z ≤ 31/10000) :
    0 ≤ quad i z ∧ quad i z ≤ 2/100000 := by
  have h : 0 ≤ c i ∧ c i ≤ 1 := by
    cases i
    · norm_num [c,Data.a2]
    · constructor <;> linarith only [LowChord.Mid.c_range.1,LowChord.Mid.c_range.2]
  have k : 1 ≤ 2*(Chart.m+1) := by linarith only [Chart.m_pos]
  have hu : 0 ≤ beta i := div_nonneg h.1 (zero_le_one.trans k)
  have hv : beta i ≤ 1 := (div_le_self h.1 k).trans h.2
  exact ⟨mul_nonneg (add_nonneg h.1 hu) (sq_nonneg _),
    (mul_le_mul (add_le_add h.2 hv) (pow_le_pow_left₀ hz hz' 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩

private theorem factor_range {i : Bool} {L U P R : ℝ} (t : Bool)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ R) (hR : R ≤ 4/10)
    (hP : L ≤ poly i z) (hp : poly i z ≤ P) (hU : P ≤ U)
    (hl : L+R*P ≤ a i-quad i z) (hu : a i-quad i z ≤ U*(999/1000)) :
    L ≤ factor t i z r ∧ factor t i z r ≤ U := by
  cases t
  · exact ⟨hP,hp.trans hU⟩
  · have h₀ : 999/1000 ≤ 1-r/Chart.m := by
      have h : r/Chart.m ≤ 1/1000 := (div_le_iff₀ Chart.m_pos).mpr
        (by linarith only [hr',hR,Chart.m_bounds.1])
      linarith only [h]
    have h₁ : 1-r/Chart.m ≤ 1 := sub_le_self _ (div_nonneg hr Chart.m_pos.le)
    have h₂ : 0 < 1-r/Chart.m := lt_of_lt_of_le (by norm_num) h₀
    have hv := mul_le_mul hr' hp (hL.trans hP) (hr.trans hr')
    have hw := mul_nonneg hr (hL.trans hP)
    exact ⟨(le_div_iff₀ h₂).mpr (by linarith only [hl,hv,mul_le_mul_of_nonneg_left h₁ hL]),
      (div_le_iff₀ h₂).mpr (by linarith only [hu,hw,mul_le_mul_of_nonneg_left h₀ (hL.trans (hP.trans (hp.trans hU)))])⟩

theorem factor_u (t : Bool) (hz : 0 ≤ z) (hz' : z ≤ 31/10000) (hr : 0 ≤ r) (hr' : r ≤ 4/10) :
    0 ≤ factor t true z r ∧ factor t true z r ≤ 81/10000 := by
  have ha := LowChord.Mid.a_range
  have hb := LowChord.Mid.b_range
  obtain ⟨hc,hd⟩ := quad_range true hz hz'
  have h := mul_le_mul hb.2 hz' hz (by norm_num)
  have k := mul_nonneg (show 0 ≤ -b true by linarith only [hb.1]) hz
  apply factor_range (P:=8/1000) t (by norm_num) hr hr' le_rfl
  all_goals try unfold poly
  all_goals linarith only [ha.1,ha.2,hc,hd,h,k]

theorem factor_w (t : Bool) (hz : 0 ≤ z) (hz' : z ≤ 31/10000) (hr : 0 ≤ r) (hr' : r ≤ 18/100) :
    39/100 ≤ factor t false z r ∧ factor t false z r ≤ 505/1000 := by
  have ha := a_w
  obtain ⟨hc,hd⟩ := quad_range false hz hz'
  have h := mul_le_mul b_w.2 hz' hz (by norm_num)
  have k := mul_nonneg b_w.1 hz
  apply factor_range (P:=505/1000) t (by norm_num) hr hr' (by norm_num)
  all_goals try unfold poly
  all_goals linarith only [ha.1,ha.2,hc,hd,h,k]

theorem factor_small (t : Bool) (hz : 0 ≤ z) (hz' : z ≤ 11/10^6) (hr : 0 ≤ r) (hr' : r ≤ 7/10000) :
    488/1000 ≤ factor t false z r ∧ factor t false z r ≤ 49/100 := by
  have ha := a_w
  obtain ⟨hc,hd⟩ := quad_range false hz (hz'.trans (by norm_num))
  have h := mul_le_mul b_w.2 hz' hz (by norm_num)
  have k := mul_nonneg b_w.1 hz
  apply factor_range (P:=49/100) t (by norm_num) hr hr' (by norm_num)
  all_goals try unfold poly
  all_goals linarith only [ha.1,ha.2,hc,hd,h,k]
end
end RingChord.Outer
