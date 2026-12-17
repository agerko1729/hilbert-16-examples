import Quartic75.Exterior.ARFactor
import Quartic75.Exterior.ARAtan
import Quartic75.Exterior.ARRange

/-! # Pointwise comparisons with elementary kernels on the circle side -/
namespace RingChord.Outer
open Quartic75 Set
open LowChord.Mid (p_range q_range)
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
section
local notation "z" => Z false true F s
local notation "l" => k false true F s
local notation "r" => rho true F s
private theorem k_lower (h : Root false true F s z) (hz : z ≤ 31/10000) :
    1149/100 - 1151/100*s^2 ≤ l := by
  have he := h.eqn
  change q*z+l=q-1+(-(q-p))*s^2 at he
  have h₁ := mul_le_mul q_range.2 hz h.pos.le (by norm_num)
  have h₂ : q-p ≤ 1151/100 := by linarith only [q_range.2,p_range.1]
  linarith only [he,h₁,q_range.1,mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)]

theorem u (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 3/1000)
    (hs : s ∈ interval false true F) (hu : |s| ≤ 994/1000) :
    0 ≤ scaled t true F s ∧ scaled t true F s ≤ 8/100 ∧
      (|s| ≤ 9/10 → scaled t true F s ≤ 5/1000) := by
  obtain ⟨h,he⟩ := axis false true hf hs
  have hk : 18/1000 < l := he.2
  have ho : |s| ≤ 1 := hu.trans (by norm_num)
  have hz : z ≤ 31/10000 := by linarith only [ht,z_bound h hk ho]
  have kl := k_lower h hz
  have hh := pow_le_pow_left₀ (abs_nonneg s) hu 2
  rw [sq_abs] at hh
  have h₀ : 11/100 ≤ l := by linarith only [kl,hh]
  have kp : 0 < l := kAt_pos _ _
  have h₁ : r ≤ 4/10 := by
    apply (div_le_iff₀ kp).mpr
    change q*z ≤ _
    linarith only [h₀,mul_le_mul q_range.2 hz h.pos.le (by norm_num)]
  obtain ⟨gp,gv⟩ := factor_u t h.pos.le hz (rho_pos h).le h₁
  have hd := mul_le_mul (tilt h hk ho).2 gv gp (by norm_num)
  rw [equation t h]
  refine ⟨div_nonneg (mul_nonneg (div_pos (Real.exp_pos F) h.pos).le gp) kp.le,
    (div_le_iff₀ kp).mpr (by linarith only [hd,h₀]),?_⟩
  intro hg
  have h₃ := pow_le_pow_left₀ (abs_nonneg s) hg 2
  rw [sq_abs] at h₃
  exact (div_le_iff₀ kp).mpr (by linarith only [hd,kl,h₃])
end

section
local notation "z" => Z false false F s
local notation "l" => k false false F s
local notation "r" => rho false F s
private theorem as_base (t : Bool) (h : Root false false F s z) :
    scaled t false F s = ((Real.exp F/z)*factor t false z r*(1+r))*base s := by
  have he := h.eqn
  change p*z+l=p-1+(q-p)*s^2 at he
  have hp : 0 < l := kAt_pos _ _
  have hh : (1+r)*base s = 1/l := by
    change (1+p*z/l)*(1/(p-1+(q-p)*s^2))=_
    rw [← he]
    have hp' : 0 < p*z+l := he.symm ▸ base_pos s
    field_simp
    ring
  rw [equation t h,mul_assoc _ (1+r),hh]
  ring

theorem w (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 3/1000)
    (hs : s ∈ interval false false F) (ho : |s| ≤ 1) :
    38/100*base s ≤ scaled t false F s ∧ scaled t false F s ≤ 61/100*base s := by
  obtain ⟨h,he⟩ := axis false false hf hs
  have hk : 18/1000 < l := he.2
  have hz : z ≤ 31/10000 := by linarith only [ht,z_bound h hk ho]
  have hr := (rho_pos h).le
  have hr' : r ≤ 18/100 := by
    apply (div_le_iff₀ (show 0 < l from kAt_pos _ _)).mpr
    change p*z ≤ _
    linarith only [hk,mul_le_mul p_range.2 hz h.pos.le (by norm_num)]
  obtain ⟨gl,gu⟩ := factor_w t h.pos.le hz hr hr'
  have gp : 0 ≤ factor t false z r := le_trans (by norm_num) gl
  have tp := (div_pos (Real.exp_pos F) h.pos).le
  have hd := tilt h hk ho
  have h₁ := mul_le_mul hd.1 gl (by norm_num) tp
  have h₂ := mul_le_mul hd.2 gu gp (by norm_num)
  have bp : 0 ≤ base s := (one_div_pos.mpr (base_pos s)).le
  rw [as_base t h]
  refine ⟨mul_le_mul_of_nonneg_right ?_ bp,mul_le_mul_of_nonneg_right ?_ bp⟩
  · exact (le_trans (by norm_num) h₁).trans
      (le_mul_of_one_le_right (mul_nonneg tp gp) (by linarith only [hr]))
  · have h₃ : 1+r ≤ 1+18/100 := by linarith only [hr']
    exact (mul_le_mul h₂ h₃ (by linarith only [hr]) (by norm_num)).trans (by norm_num)

theorem w_small (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 1/10^5)
    (hs : s ∈ interval false false F) (ho : |s| ≤ 1) :
    481/1000*base s ≤ scaled t false F s ∧ scaled t false F s ≤ 495/1000*base s := by
  obtain ⟨h,he⟩ := axis false false hf hs
  have hk : 18/1000 < l := he.2
  have hz : z ≤ 11/10^6 := by linarith only [ht,z_bound h hk ho]
  have hr := (rho_pos h).le
  have hr' : r ≤ 7/10000 := by
    apply (div_le_iff₀ (show 0 < l from kAt_pos _ _)).mpr
    change p*z ≤ _
    linarith only [hk,mul_le_mul p_range.2 hz h.pos.le (by norm_num)]
  obtain ⟨gl,gu⟩ := factor_small t h.pos.le hz hr hr'
  have gp : 0 ≤ factor t false z r := le_trans (by norm_num) gl
  have tp := (div_pos (Real.exp_pos F) h.pos).le
  have hd := tilt h hk ho
  have h₁ := mul_le_mul hd.1 gl (by norm_num) tp
  have h₂ := mul_le_mul hd.2 gu gp (by norm_num)
  have bp : 0 ≤ base s := (one_div_pos.mpr (base_pos s)).le
  rw [as_base t h]
  refine ⟨mul_le_mul_of_nonneg_right ?_ bp,mul_le_mul_of_nonneg_right ?_ bp⟩
  · exact (le_trans (by norm_num) h₁).trans
      (le_mul_of_one_le_right (mul_nonneg tp gp) (by linarith only [hr]))
  · have h₃ : 1+r ≤ 1+7/10000 := by linarith only [hr']
    exact (mul_le_mul h₂ h₃ (by linarith only [hr]) (by norm_num)).trans (by norm_num)
end
end
end RingChord.Outer
