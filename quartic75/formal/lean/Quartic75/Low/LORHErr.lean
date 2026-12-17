import Quartic75.Low.LORHBase

/-! # Effect of the reference at decreasing levels -/
namespace LowChord.RH
noncomputable section
open Quartic75
set_option autoImplicit false

abbrev Accurate := -101/10^16002 < EllipseRef.reference ∧ EllipseRef.reference < -99/10^16002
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

private theorem product {t : ℝ} (ha : 1544/10^25 ≤ t) (hb : t ≤ 2000/10^25) :
    1485 ≤ center*extra t ∧ center*extra t ≤ 1717 := by
  obtain ⟨al,au⟩ := ctr hp
  obtain ⟨bl,bu⟩ := extra_bounds ha hb
  exact ⟨le_trans (by norm_num) (mul_le_mul al bl (by norm_num) (by linarith only [al])),
    le_trans (mul_le_mul au bu (by linarith only [bl]) (by norm_num)) (by norm_num)⟩

private theorem low {n : ℕ} (hn : 1544 ≤ n ∧ n ≤ 2000)
    (h : Real.exp F ≤ n/10^25) : 1485*base n ≤ -ref F := by
  have hl : (1544:ℝ) ≤ n := by exact_mod_cast hn.1
  have hu : (n:ℝ) ≤ 2000 := by exact_mod_cast hn.2
  have hd : (0:ℝ) < n/10^25 := by linarith only [hl]
  have hg := product hp (t := n/10^25) (by linarith only [hl]) (by linarith only [hu])
  have he := anti hp (F := F) (G := Real.log (n/10^25)) (by rwa [Real.exp_log hd])
  rw [base_eq n (by omega)] at he
  exact (mul_le_mul_of_nonneg_right hg.1 (by unfold base; have := EllipseRef.A_pos; positivity)).trans he

private theorem high {n : ℕ} (hn : 1544 ≤ n ∧ n ≤ 2000)
    (h : n/10^25 ≤ Real.exp F) : -ref F ≤ 1717*base n := by
  have hl : (1544:ℝ) ≤ n := by exact_mod_cast hn.1
  have hu : (n:ℝ) ≤ 2000 := by exact_mod_cast hn.2
  have hd : (0:ℝ) < n/10^25 := by linarith only [hl]
  have hg := product hp (t := n/10^25) (by linarith only [hl]) (by linarith only [hu])
  have he := anti hp (G := F) (F := Real.log (n/10^25)) (by rwa [Real.exp_log hd])
  rw [base_eq n (by omega)] at he
  exact he.trans (mul_le_mul_of_nonneg_right hg.2 (by unfold base; have := EllipseRef.A_pos; positivity))

theorem lower_of (h : Real.exp F ≤ 1544/10^25) : ref F ≤ -(10^6) := by
  have he := low hp (n:=1544) (by decide) h
  linarith only [he,at44]

theorem upper_of (h : 1546/10^25 ≤ Real.exp F) : -500000 ≤ ref F := by
  have he := high hp (n:=1546) (by decide) h
  linarith only [he,at46.2]

theorem slope_of (h : Real.exp F ≤ 1546/10^25) : ref F ≤ -100000 := by
  have he := low hp (n:=1546) (by decide) h
  linarith only [he,at46.1]

theorem small_of (h : 2/1000 ≤ Real.exp F) : -1 ≤ ref F ∧ ref F ≤ 0 := by
  have hg : (2000:ℝ)/10^25 ≤ Real.exp F := (le_trans (by norm_num) h)
  have he := high hp (n:=2000) (by decide) hg
  exact ⟨by linarith only [he,at20],sign hp⟩

#print axioms lower_of
end
end LowChord.RH
