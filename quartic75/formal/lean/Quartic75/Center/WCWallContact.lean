import Quartic75.Center.WCWallBase

/-!
# The level conic and the two contacts

Using the interval for m, we bound the relevant real powers by
integer powers. At the two ends of the left interval the wall conic
lies on opposite sides of the level conic.
-/

namespace WideChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

variable {z b : ℝ}

theorem k_init (hb : b ∈ right) : k (Q b) b = K b := by
  change Real.exp (Chart.m*(Real.log (Q b) + Real.log (K b)/Chart.m - Real.log (Q b))) = K b
  rw [add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (K_pos (right_sub hb))]

theorem kz_der (hz : z ∈ span) (_hb : b ∈ right) :
    HasDerivAt (fun t => k t b) (-Chart.m/z*k z b) z := by
  have h : 0 < z := by linarith only [hz.1]
  apply ((((hasDerivAt_id' z).log h.ne').const_sub (f b)).const_mul Chart.m).exp.congr_deriv
  unfold k
  ring

lemma k_formula (hz : 0 < z) (hb : b ∈ right) : k z b = K b * (Q b/z)^Chart.m := by
  have hq := Q_pos (right_sub hb)
  rw [← k_init hb,Real.rpow_def_of_pos (div_pos hq hz),Real.log_div hq.ne' hz.ne',k,k,← Real.exp_add]
  congr 1
  ring

namespace Wall

lemma lower_power {t : ℝ} (hz : 0 < z) (hb : b ∈ right)
    (ht : 0 < t) (ht' : t ≤ 1) (hl : t ≤ Q b/z) :
    (43220/10^5) * t^(736:ℕ) ≤ k z b := by
  have hd : t^(736:ℕ) ≤ t^Chart.m := by
    rw [← Real.rpow_natCast _ 736]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht' Chart.m_bounds.2.le
  rw [k_formula hz hb]
  exact mul_le_mul (K_right_bounds hb).1 (hd.trans (Real.rpow_le_rpow ht.le hl Chart.m_pos.le))
    (pow_nonneg ht.le _) (K_pos (right_sub hb)).le

lemma upper_power {t : ℝ} {n : ℕ} (hz : 0 < z) (hb : b ∈ right)
    (hu : Q b/z ≤ t) (ht : t^Chart.m ≤ t^n) :
    k z b ≤ (43223/10^5) * t^n := by
  have hp := (div_pos (Q_pos (right_sub hb)) hz).le
  rw [k_formula hz hb]
  exact mul_le_mul (K_right_bounds hb).2 ((Real.rpow_le_rpow hp hu Chart.m_pos.le).trans ht)
    (Real.rpow_nonneg hp _) (by norm_num)

lemma bracket {x : ℝ} (hx : x ∈ domain) :
    K x < k (Q x) b ↔ f x < f b := by
  have h := Real.exp_log (K_pos hx)
  rw [← h,k,Real.exp_lt_exp]
  change _ ↔ Real.log (Q x) + Real.log (K x) / Chart.m < _
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ Chart.m_pos,mul_comm]

lemma bracket' {x : ℝ} (hx : x ∈ domain) :
    k (Q x) b < K x ↔ f b < f x := by
  rw [← Real.exp_log (K_pos hx),k,Real.exp_lt_exp]
  change _ ↔ _ < Real.log (Q x) + Real.log (K x) / Chart.m
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ Chart.m_pos,mul_comm]

end Wall

theorem k_bounds (hz : z ∈ span) (hb : b ∈ right) : 91/1000 ≤ k z b ∧ k z b ≤ 45/100 := by
  have hp : 0 < z := by linarith only [hz.1]
  have hl : 997899/10^6 ≤ Q b/z :=
    (le_div_iff₀ hp).mpr (by linarith only [(Wall.Q_right_bounds hb).1,hz.2])
  have hu : Q b/z ≤ 1000004/10^6 :=
    (div_le_iff₀ hp).mpr (by linarith only [(Wall.Q_right_bounds hb).2,hz.1])
  have ht : (1000004/10^6:ℝ)^Chart.m ≤ (1000004/10^6:ℝ)^(736:ℕ) := by
    rw [← Real.rpow_natCast _ 736]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) Chart.m_bounds.2.le
  constructor
  · calc
      _ ≤ (43220/10^5:ℝ) * (9349/10^4)^23 := by norm_num
      _ ≤ (43220/10^5:ℝ) * (997899/10^6)^736 := by
        rw [show 736=32*23 by rfl,pow_mul]
        gcongr
        norm_num
      _ ≤ k z b := Wall.lower_power hp hb (by norm_num) (by norm_num) hl
  · calc
      _ ≤ (43223/10^5:ℝ) * (1000004/10^6)^736 := Wall.upper_power hp hb hu ht
      _ ≤ (43223/10^5:ℝ) * (10002/10^4)^23 := by
        rw [show 736=32*23 by rfl,pow_mul]
        gcongr
        norm_num
      _ ≤ _ := by norm_num

namespace Wall

private lemma match_left (hb : b ∈ right) : f (-7987/100000) < f b := by
  let x : ℝ := -7987/100000
  have hx : x ∈ domain := by norm_num [domain,x]
  have hq : Q x ≤ 9272529/10^7 := by
    rw [Q_eq]
    dsimp only [x]
    linarith only [Q0.2]
  have hk : K x < 93/1000 := by
    rw [K_eq]
    dsimp only [x]
    linarith only [K0.2,b_range.1,a_range.1]
  have hl : 997918/10^6 ≤ Q b/Q x :=
    (le_div_iff₀ (Q_pos hx)).mpr (by linarith only [(Q_right_bounds hb).1,hq])
  apply (bracket hx).mp
  calc
    _ < 93/1000 := hk
    _ ≤ (43220/10^5:ℝ)*(93547/10^5)^23 := by norm_num
    _ ≤ (43220/10^5:ℝ)*(997918/10^6)^736 := by
      rw [show 736=32*23 by rfl,pow_mul]
      gcongr
      norm_num
    _ ≤ _ := lower_power (Q_pos hx) hb (by norm_num) (by norm_num) hl

private lemma match_right (hb : b ∈ right) : f b < f (-7977/100000) := by
  let x : ℝ := -7977/100000
  have hx : x ∈ domain := by norm_num [domain,x]
  have hq : 9272687/10^7 ≤ Q x := by
    rw [Q_eq]
    dsimp only [x]
    linarith only [Q0.1]
  have hk : 93/1000 < K x := by
    rw [K_eq]
    dsimp only [x]
    linarith only [K0.1,b_range.2,a_range.2]
  have hu : Q b/Q x ≤ 997902/10^6 :=
    (div_le_iff₀ (Q_pos hx)).mpr (by linarith only [(Q_right_bounds hb).2,hq])
  have ht : (997902/10^6:ℝ)^Chart.m ≤ (997902/10^6:ℝ)^(735:ℕ) := by
    rw [← Real.rpow_natCast _ 735]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) Chart.m_bounds.1.le
  apply (bracket' hx).mp
  calc
    _ ≤ (43223/10^5:ℝ)*(997902/10^6)^735 := upper_power (Q_pos hx) hb hu ht
    _ ≤ (43223/10^5:ℝ)*(95686/10^5)^35 := by
      rw [show 735=21*35 by rfl,pow_mul]
      gcongr
      norm_num
    _ ≤ 93/1000 := by norm_num
    _ < K x := hk

lemma matched (hb : b ∈ right) : A b ∈ left ∧ f (A b) = f b := by
  unfold A
  apply Classical.epsilon_spec (p := fun a => a ∈ left ∧ f a = f b)
  have hs : Icc (-7987/100000:ℝ) (-7977/100000) ⊆ domain :=
    fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hc : ContinuousOn f (Icc (-7987/100000:ℝ) (-7977/100000)) :=
    fun _ hx => (f_der (hs hx)).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo (by norm_num) hc ⟨match_left hb, match_right hb⟩

end Wall

theorem av (hb : b ∈ right) : A b ∈ left := (Wall.matched hb).1

theorem a_eq (hb : b ∈ right) : f (A b) = f b := (Wall.matched hb).2

end
end WideChord
