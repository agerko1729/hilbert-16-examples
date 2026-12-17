import Quartic75.Low.LOEndBase

/-! # Thin inward strips next to the two ellipse endpoints -/
namespace LowChord
open Quartic75 Set

noncomputable section
set_option autoImplicit false

abbrev Window (F : ℝ) := 154/10^24 ≤ Real.exp F ∧ Real.exp F ≤ 11413/10^5
def tip (j : Bool) := if j then epX j-35/10^7 else epX j+35/10^7
def strip (j : Bool) := uIcc (epX j) (tip j)
def heightW (t : ℝ) := Q t ^ Chart.m * K t

variable {t : ℝ} {j : Bool}

theorem strip_l : strip false = Icc (epX false) (epX false+35/10^7) :=
  uIcc_of_le (le_add_of_nonneg_right (by norm_num))

theorem strip_r : strip true = Icc (epX true-35/10^7) (epX true) :=
  uIcc_of_ge (sub_le_self _ (by norm_num))

theorem strip_left (ht : t ∈ strip false) : -1167386/10^7 ≤ t ∧ t ≤ -1167350/10^7 := by
  rw [strip_l] at ht
  constructor <;> linarith only [ep_left.1,ep_left.2,ht.1,ht.2]

theorem strip_right (ht : t ∈ strip true) : 9042495/10^7 ≤ t ∧ t ≤ 9042531/10^7 := by
  rw [strip_r] at ht
  constructor <;> linarith only [ep_right.1,ep_right.2,ht.1,ht.2]

namespace Bounds
def stripI (j : Bool) := if j then intI 9042495 9042531 (10^7)
  else intI (-1167386) (-1167350) (10^7)

theorem stripF (ht : t ∈ strip j) : Fit (stripI j) t := by
  cases j
  · exact intF _ _ (10^7) (by norm_num) (by
      push_cast; constructor <;> linarith only [(strip_left ht).1,(strip_left ht).2])
  · exact intF _ _ (10^7) (by norm_num) (by
      push_cast; constructor <;> linarith only [(strip_right ht).1,(strip_right ht).2])
end Bounds

theorem strip_Q (ht : t ∈ strip j) : 11595/10^5 ≤ Q t ∧ Q t ≤ 1 := by
  have h := (Bounds.QF (Bounds.stripF ht)).range 11595 (10^5) (10^5)
    (by cases j <;> decide +kernel)
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem strip_Qp (ht : t ∈ strip j) : 0 < Q t := by linarith only [(strip_Q ht).1]

theorem strip_split (ht : t ∈ strip j) :
    K t = Dyadic.Contact.a*|t-epX j| * |t-epX (!j)| ∧
      102/100 ≤ |t-epX (!j)| ∧ |t-epX (!j)| ≤ 103/100 ∧ |t-epX j| ≤ 35/10^7 := by
  rw [K_split]
  cases j
  · have hl := strip_left ht
    rw [strip_l] at ht
    simp only [Bool.not_false, abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonpos (show t-epX true ≤ 0 by linarith only [hl.2,ep_right.1])]
    refine ⟨by ring,?_,?_,?_⟩ <;> linarith only [hl.1,hl.2,ep_right.1,ep_right.2,ht.2]
  · have hr := strip_right ht
    rw [strip_r] at ht
    simp only [Bool.not_true, abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonneg (show 0 ≤ t-epX false by linarith only [hr.1,ep_left.2])]
    refine ⟨by ring,?_,?_,?_⟩ <;> linarith only [hr.1,hr.2,ep_left.1,ep_left.2,ht.1]

theorem strip_K (ht : t ∈ strip j) : 0 ≤ K t ∧ K t ≤ 93/10^7 := by
  obtain ⟨he,_,hm,hr⟩ := strip_split ht
  rw [he]
  have ha := Dyadic.Contact.a_pos
  refine ⟨by positivity,?_⟩
  have hv := mul_le_mul WideChord.Wall.a_range.2 hr (abs_nonneg _) (by norm_num)
  exact (mul_le_mul hv hm (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem tip_lower (j : Bool) : 9/10^6 ≤ K (tip j) := by
  obtain ⟨he,hm,_,_⟩ := strip_split (show tip j ∈ strip j from right_mem_uIcc)
  have hd : |tip j-epX j| = 35/10^7 := by
    cases j <;> simp only [tip,Bool.false_eq_true,if_false,if_true] <;>
      ring_nf <;> norm_num
  rw [he,hd]
  have hv := mul_le_mul_of_nonneg_right WideChord.Wall.a_range.1 (show (0:ℝ) ≤ 35/10^7 by norm_num)
  exact le_trans (by norm_num) (mul_le_mul hv hm (by norm_num) (mul_nonneg Dyadic.Contact.a_pos.le (by norm_num)))

theorem weight_exp (F : ℝ) : weight F = (Real.exp F)^Chart.m := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,weight,mul_comm]

theorem Window.tip_bound {F : ℝ} (hf : Window F) (j : Bool) : weight F ≤ heightW (tip j) := by
  let z := Q (tip j)
  have hs : tip j ∈ strip j := right_mem_uIcc
  have hq := strip_Qp hs
  have hr : Real.exp F / z ≤ 11413/11595 :=
    (div_le_iff₀ hq).mpr (by linarith only [hf.2,(strip_Q hs).1])
  have h : (Real.exp F / z)^Chart.m ≤ 9/10^6 := by
    calc
      _ ≤ (11413/11595:ℝ)^Chart.m :=
        Real.rpow_le_rpow (div_pos (Real.exp_pos _) hq).le hr Chart.m_pos.le
      _ ≤ (11413/11595:ℝ)^((735:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast Chart.m_bounds.1.le)
      _ ≤ _ := by
        rw [Real.rpow_natCast,show (735:ℕ)=35*21 by decide,pow_mul]
        exact (pow_le_pow_left₀ (by positivity)
          (show (11413/11595:ℝ)^35 ≤ 575/1000 by norm_num) 21).trans (by norm_num)
  rw [Real.div_rpow (Real.exp_pos _).le hq.le,← weight_exp] at h
  unfold heightW
  rw [mul_comm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hq _)).mp (h.trans (tip_lower j))

end
end LowChord
