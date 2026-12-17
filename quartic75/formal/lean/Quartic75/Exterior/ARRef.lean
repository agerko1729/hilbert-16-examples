import Quartic75.Exterior.ARData
import Quartic75.Low.LORH

/-! # The ellipse reference in the innermost annular windows -/
namespace RingChord.Ref
noncomputable section
open Quartic75
open LowChord (weight_pos)
open LowChord.RH (base base_eq a_bounds m_bounds center extra at20 Accurate accurate)
set_option autoImplicit false
local notation "a" => EllipseRef.A
local notation "m" => Chart.m

theorem extra_bounds {t : ℝ} (hl : 1469/10^25 ≤ t) (hu : t ≤ 2000/10^25) :
    15 ≤ extra t ∧ extra t ≤ 17 := by
  have hp : 0 < t := by linarith only [hl]
  have hg : 4*10^21 ≤ a/t := by
    rw [le_div_iff₀ hp]
    linarith only [hu,a_bounds.1]
  have hs : a/t ≤ 10^22 := by
    rw [div_le_iff₀ hp]
    linarith only [hl,a_bounds.2]
  have hf : 0 ≤ Real.log (a/t) := Real.log_nonneg (by linarith only [hg])
  have hz : 0 < a/t := div_pos EllipseRef.A_pos hp
  have h₁ : (15:ℝ)^91 ≤ (a/t)^5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hg 5)
  have h₂ : a/t ≤ (17:ℝ)^18 := hs.trans (by norm_num)
  have hA := Real.log_le_log (by positivity) h₁
  have hB := Real.log_le_log hz h₂
  simp only [Real.log_pow,Nat.cast_ofNat] at hA hB
  constructor
  · rw [← Real.exp_log (by norm_num : (0:ℝ)<15),extra,Real.exp_le_exp]
    linarith only [hA,mul_le_mul_of_nonneg_right m_bounds.1 hf]
  · rw [← Real.exp_log (by norm_num : (0:ℝ)<17),extra,Real.exp_le_exp]
    linarith only [hB,mul_le_mul_of_nonneg_right m_bounds.2 hf]

private theorem below (n c : ℕ) (hn : 0 < n)
    (hh : c*n^735*(10^5)^734 ≤ 92020^734*10^2373) : (c:ℝ) ≤ base n := by
  have he : (c:ℝ)*n^735*((10:ℝ)^5)^734 ≤ 92020^734*10^2373 := by exact_mod_cast hh
  unfold base
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (92020/10^5:ℝ)^734 * 10^2373 := by
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact he
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a_bounds.1 _) (by positivity)

private theorem above (n c d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hh : 92021^734*10^2373*d ≤ c*n^735*(10^5)^734) : base n ≤ (c:ℝ)/d := by
  have he : (92021:ℝ)^734*10^2373*d ≤ (c:ℝ)*n^735*((10:ℝ)^5)^734 := by exact_mod_cast hh
  unfold base
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (92021/10^5:ℝ)^734 * 10^2373 * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ EllipseRef.A_pos.le a_bounds.2 _) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact he

theorem lower₁ : 5300000000000000000 ≤ base 1469 :=
  below 1469 5300000000000000000 (by decide) (by decide +kernel)
theorem lower₂ : 1190000000000000000 ≤ base 1472 :=
  below 1472 1190000000000000000 (by decide) (by decide +kernel)
theorem upper₂ : base 1472 ≤ 1210000000000000000 := by
  simpa only [Nat.cast_one,div_one,Nat.cast_ofNat] using
    above 1472 1210000000000000000 1 (by decide) (by decide) (by decide +kernel)

section
variable (hp : Accurate) {F G : ℝ}
include hp

private theorem ctr : 99 ≤ center ∧ center ≤ 101 := by
  have hd : (0:ℝ) < 10^16002 := by positivity
  have hl := (div_lt_iff₀ hd).mp hp.1
  have hu := (lt_div_iff₀ hd).mp hp.2
  unfold center
  rw [neg_mul]
  exact ⟨le_neg.mpr hu.le,neg_le.mpr hl.le⟩

private theorem nn : 0 ≤ -EllipseRef.reference := neg_nonneg.mpr
  (le_trans hp.2.le (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

private theorem sign : ref F ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg EllipseRef.A_pos.le _)
      (neg_nonneg.mp (nn hp))) (weight_pos _).le

private theorem anti (h : Real.exp F ≤ Real.exp G) : -ref G ≤ -ref F := by
  have he : weight F ≤ weight G := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mp h) Chart.m_pos.le)
  unfold ref
  rw [← neg_div,← neg_div,← mul_neg]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (Real.rpow_nonneg EllipseRef.A_pos.le _) (nn hp)) (weight_pos F) he

private theorem product {t : ℝ} (ha : 1469/10^25 ≤ t) (hb : t ≤ 2000/10^25) :
    1485 ≤ center*extra t ∧ center*extra t ≤ 1717 := by
  obtain ⟨al,au⟩ := ctr hp
  obtain ⟨bl,bu⟩ := extra_bounds ha hb
  exact ⟨le_trans (by norm_num) (mul_le_mul al bl (by norm_num) (by linarith only [al])),
    le_trans (mul_le_mul au bu (by linarith only [bl]) (by norm_num)) (by norm_num)⟩

private theorem low {n : ℕ} (hn : 1469 ≤ n ∧ n ≤ 2000)
    (h : Real.exp F ≤ n/10^25) : 1485*base n ≤ -ref F := by
  have hl : (1469:ℝ) ≤ n := by exact_mod_cast hn.1
  have hu : (n:ℝ) ≤ 2000 := by exact_mod_cast hn.2
  have hd : (0:ℝ) < n/10^25 := by linarith only [hl]
  have hg := product hp (t := n/10^25) (by linarith only [hl]) (by linarith only [hu])
  have he := anti hp (F := F) (G := Real.log (n/10^25)) (by rwa [Real.exp_log hd])
  rw [base_eq n (by omega)] at he
  exact (mul_le_mul_of_nonneg_right hg.1 (by unfold base; have := EllipseRef.A_pos; positivity)).trans he

private theorem high {n : ℕ} (hn : 1469 ≤ n ∧ n ≤ 2000)
    (h : n/10^25 ≤ Real.exp F) : -ref F ≤ 1717*base n := by
  have hl : (1469:ℝ) ≤ n := by exact_mod_cast hn.1
  have hu : (n:ℝ) ≤ 2000 := by exact_mod_cast hn.2
  have hd : (0:ℝ) < n/10^25 := by linarith only [hl]
  have hg := product hp (t := n/10^25) (by linarith only [hl]) (by linarith only [hu])
  have he := anti hp (G := F) (F := Real.log (n/10^25)) (by rwa [Real.exp_log hd])
  rw [base_eq n (by omega)] at he
  exact he.trans (mul_le_mul_of_nonneg_right hg.2 (by unfold base; have := EllipseRef.A_pos; positivity))

end
variable {F : ℝ}
theorem first (he : Real.exp F = 1469/10^25) : Real.exp F*ref F < -1 := by
  have h := low accurate (n:=1469) (by decide) he.le
  rw [he]
  linarith only [h,lower₁]
theorem second (he : Real.exp F = 1472/10^25) : -31/100 < Real.exp F*ref F := by
  have h := high accurate (n:=1472) (by decide) he.ge
  rw [he]
  linarith only [h,upper₂]
theorem both (he : 1469/10^25 ≤ Real.exp F) (he' : Real.exp F ≤ 1472/10^25) :
    Real.exp F*ref F ≤ -(25/100) := by
  have h := low accurate (n:=1472) (by decide) he'
  linarith only [h,lower₂,mul_le_mul_of_nonpos_right he (sign accurate (F:=F))]
theorem small (he : 2000/10^25 ≤ Real.exp F) : -1 ≤ ref F ∧ ref F ≤ 0 := by
  have h := high accurate (n:=2000) (by decide) he
  exact ⟨by linarith only [h,at20],sign accurate⟩

#print axioms first
end
end RingChord.Ref
