import Quartic77.Exterior.Wall
import Quartic77.Macro.LOPower

/-! # Contacts near the ellipse at the four low central levels -/

namespace Low77
open Set Quartic77.Fixed Quartic77.Fixed.Dyadic
noncomputable section
variable {s F : ℝ}

theorem q_range (h : s ∈ Icc (epX false) (epX true)) : 4929/10^5 ≤ Q s ∧ Q s ≤ 1 := by
  rw [Q_eq]
  have d : 0 ≤ (Data.d:ℝ) ∧ (Data.d:ℝ) ≤ 283412/10^6 := by
    have hd : 283411314741/10^12 ≤ (Data.d:ℝ) ∧ (Data.d:ℝ) ≤ 283411314742/10^12 :=
      Peak77.d_sharp
    constructor <;> linarith only [hd.1,hd.2]
  have h₁ : |s| ≤ 932941/10^6 := by
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,ep_left.1,ep_right.2]
  have h₂ := pow_le_pow_left₀ (abs_nonneg s) h₁ 2
  rw [sq_abs] at h₂
  constructor
  · linarith only [h₂,pow_le_pow_left₀ d.1 d.2 2]
  · linarith only [sq_nonneg s,sq_nonneg (Data.d:ℝ)]

theorem interior_of_positive (h : 0 < K s) : s ∈ Ioo (epX false) (epX true) := by
  rw [K_split,mul_assoc] at h
  have hh := pos_of_mul_pos_right h Contact.a_pos.le
  rcases mul_pos_iff.mp hh with he | he
  · exact ⟨sub_pos.mp he.1,sub_pos.mp he.2⟩
  · exfalso
    linarith only [he.1,he.2,ep_order]

theorem k_height (hq : 0 < Q s) (hk : 0 < K s) (he : Contact.height s = F) :
    K s = (Real.exp F / Q s)^2789 := by
  have hd : Real.log (K s) = (2789:ℕ) * Real.log (Real.exp F / Q s) := by
    rw [Real.log_div (Real.exp_ne_zero F) hq.ne',Real.log_exp]
    change Real.log (Q s) + Real.log (K s)/Chart.m = F at he
    rw [Chart.m_eq] at he
    norm_num only [Nat.cast_ofNat]
    linarith only [he]
  rw [← Real.exp_log hk,hd,Real.exp_nat_mul,Real.exp_log (div_pos (Real.exp_pos _) hq)]

private theorem ratio_bound :
    (985/1000 : ℝ)^2789 ≤ 1/10^17 := by
  have h : (985/1000 : ℝ)^160 ≤ 1/10 := by norm_num
  calc
    _ ≤ (985/1000 : ℝ)^(160*17) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = ((985/1000 : ℝ)^160)^17 := pow_mul _ _ _
    _ ≤ (1/10:ℝ)^17 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := one_div_pow _ _

theorem small_contact (hu : Real.exp F ≤ 485/10000) (hq : 0 < Q s) (hk : 0 < K s)
    (he : Contact.height s = F) :
    K s ≤ 1/10^17 := by
  have hi := (q_range (Ioo_subset_Icc_self (interior_of_positive hk))).1
  have h : Real.exp F / Q s ≤ 985/1000 :=
    (div_le_iff₀ hq).mpr (by linarith only [hu,hi])
  rw [k_height hq hk he]
  exact (pow_le_pow_left₀ (by positivity) h _).trans ratio_bound

theorem location (hu : Real.exp F ≤ 485/10000)
    (hc : Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F)) (j : Bool) :
    |x j F-epX j| ≤ 1/10^16 := by
  have pos : 0 < Q (x j F) ∧ 0 < K (x j F) := by
    cases j
    · exact hc.apos
    · exact hc.bpos
  have eq : Contact.height (x j F) = F := by
    cases j
    · linarith only [hc.left]
    · linarith only [hc.right]
  have hs := small_contact hu pos.1 pos.2 eq
  have hz := interior_of_positive pos.2
  have ha : 1 ≤ Contact.a := by linarith only [a_range.1]
  rw [K_split] at hs
  have hl : 0 ≤ x j F - epX false := sub_nonneg.mpr hz.1.le
  have hr : 0 ≤ epX true - x j F := sub_nonneg.mpr hz.2.le
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hl) hr
  rcases j with _|_
  · have hh : 1/10 ≤ epX true - x false F := by
      have ht : x false F < Contact.xi := hc.a_lt
      linarith only [ht,ChordForm.xi_range.2,ep_right.1]
    rw [abs_of_nonneg hl]
    linarith only [h,hs,mul_le_mul_of_nonneg_left hh hl]
  · have hh : 1/10 ≤ x true F - epX false := by
      have ht : Contact.xi < x true F := hc.b_gt
      linarith only [ht,ChordForm.xi_range.1,ep_left.2]
    rw [abs_sub_comm,abs_of_nonneg hr]
    linarith only [h,hs,mul_le_mul_of_nonneg_right hh hr]

/-- The lower windows lie below t=.0485 and above log-height −31. -/
structure Low (F : ℝ) : Prop where
  good : Good F
  floor : -31 < F
  ceiling : Real.exp F ≤ 485/10000

theorem Low.loc (h : Low F) (j : Bool) : |x j F-epX j| ≤ 1/10^16 :=
  location h.ceiling h.good.contacts j

theorem Low.smallK (h : Low F) (j : Bool) : K (x j F) ≤ 1/10^17 :=
  small_contact h.ceiling (h.good.pos j).1 (h.good.pos j).2 (h.good.height j)

end
end Low77
