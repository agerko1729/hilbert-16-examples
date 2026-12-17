import Quartic75.Exterior.EPData

/-! # Location of the peak chart and its origin -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

private lemma cast_range {x y z : ℚ} (h : x ≤ y ∧ y ≤ z) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ z := ⟨Rat.cast_le.mpr h.1,Rat.cast_le.mpr h.2⟩

lemma p_sharp : 102575234/10^8 ≤ p ∧ p ≤ 102575235/10^8 := by
  have h := cast_range Data.p_bounds
  push_cast at h
  change _ ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma q_sharp : 1253180008/10^8 ≤ q ∧ q ≤ 1253180009/10^8 := by
  have h := cast_range Data.q_bounds
  push_cast at h
  change _ ≤ (Data.q:ℝ) ∧ (Data.q:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma d_sharp : 25761978/10^8 ≤ d ∧ d ≤ 25761979/10^8 := by
  have h := cast_range Data.d_bounds
  push_cast at h
  change _ ≤ (Data.d:ℝ) ∧ (Data.d:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

lemma c_sharp : 93108925/10^8 ≤ c ∧ c ≤ 93108927/10^8 := by
  have h := cast_range Data.t_bounds
  push_cast at h
  unfold c Data.c
  push_cast
  have hp : 0 < 1+(Data.t:ℝ)^2 := by positivity
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith only [h.1,h.2]

lemma e_sharp : 36479143/10^8 ≤ e ∧ e ≤ 36479145/10^8 := by
  have h := cast_range Data.t_bounds
  push_cast at h
  unfold e Data.e
  push_cast
  have hp : 0 < 1+(Data.t:ℝ)^2 := by positivity
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith only [h.1,h.2]

lemma a_sharp : 294937/10^5 ≤ a ∧ a ≤ 294939/10^5 := by
  obtain ⟨pl,pu⟩ := p_sharp
  have hp : 0 < p := by linarith only [pl]
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨el,eu⟩ := e_sharp
  have he : 0 < e := by linarith only [el]
  unfold a
  constructor
  · calc
      _ ≤ (102575234/10^8:ℝ) + (1253180008/10^8)*(36479143/10^8)^2/(93108927/10^8)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (102575235/10^8:ℝ) + (1253180009/10^8)*(36479145/10^8)^2/(93108925/10^8)^2 := by gcongr
      _ ≤ _ := by norm_num

lemma k0_sharp : 66633/10^5 ≤ k0 ∧ k0 ≤ 66635/10^5 := by
  obtain ⟨pl,pu⟩ := p_sharp
  have hp : 0 < p := by linarith only [pl]
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨dl,du⟩ := d_sharp
  have hd : 0 < d := by linarith only [dl]
  obtain ⟨al,au⟩ := a_sharp
  have ha : 0 < a := by linarith only [al]
  unfold k0
  constructor
  · calc
      _ ≤ 1-(102575235/10^8:ℝ)*(1253180009/10^8)*(25761979/10^8)^2 /
          ((294937/10^5)*(93108925/10^8)^2) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1-(102575234/10^8:ℝ)*(1253180008/10^8)*(25761978/10^8)^2 /
          ((294939/10^5)*(93108927/10^8)^2) := by gcongr
      _ ≤ _ := by norm_num

theorem u0_bounds : 460/1000 < u0 ∧ u0 < 461/1000 := by
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨el,eu⟩ := e_sharp
  have he : 0 < e := by linarith only [el]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨dl,du⟩ := d_sharp
  have hd : 0 < d := by linarith only [dl]
  obtain ⟨al,au⟩ := a_sharp
  have ha : 0 < a := by linarith only [al]
  unfold u0
  constructor
  · calc
      _ < (1253180008/10^8:ℝ)*(36479143/10^8)*(25761978/10^8) /
          ((294939/10^5)*(93108927/10^8)^2) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1253180009/10^8:ℝ)*(36479145/10^8)*(25761979/10^8) /
          ((294937/10^5)*(93108925/10^8)^2) := by gcongr
      _ < _ := by norm_num

theorem p_bounds : 1025/1000 < p ∧ p < 1026/1000 := by
  constructor <;> linarith only [p_sharp.1,p_sharp.2]

theorem q_bounds : 1253/100 < q ∧ q < 1254/100 := by
  constructor <;> linarith only [q_sharp.1,q_sharp.2]

theorem d_bounds : 257/1000 < d ∧ d < 258/1000 := by
  constructor <;> linarith only [d_sharp.1,d_sharp.2]

theorem c_bounds : 93/100 < c ∧ c < 94/100 := by
  constructor <;> linarith only [c_sharp.1,c_sharp.2]

theorem e_bounds : 36/100 < e ∧ e < 37/100 := by
  constructor <;> linarith only [e_sharp.1,e_sharp.2]

theorem a_bounds : 294/100 < a ∧ a < 296/100 := by
  constructor <;> linarith only [a_sharp.1,a_sharp.2]

theorem k0_bounds : 66/100 < k0 ∧ k0 < 67/100 := by
  constructor <;> linarith only [k0_sharp.1,k0_sharp.2]

theorem vmin_sq : a*vmin^2=k0 := by
  have ha : 0 < a := by linarith only [a_bounds.1]
  have hk : 0 < k0 := by linarith only [k0_bounds.1]
  rw [vmin,Real.sq_sqrt (div_pos hk ha).le,mul_div_cancel₀ _ ha.ne']

theorem vmin_bounds : 475/1000 < vmin ∧ vmin < 476/1000 := by
  have hv : 0 ≤ vmin := Real.sqrt_nonneg _
  have hl := mul_le_mul_of_nonneg_right a_sharp.1 (sq_nonneg vmin)
  have hu := mul_le_mul_of_nonneg_right a_sharp.2 (sq_nonneg vmin)
  rw [vmin_sq] at hl hu
  constructor <;> nlinarith only [hl,hu,hv,k0_sharp.1,k0_sharp.2]

theorem l_bounds : 19/1000 < l ∧ l < 2/100 := by
  unfold l v0
  constructor <;> linarith only [u0_bounds.1,u0_bounds.2]

theorem kref_bounds : 13/1000 < k v0 ∧ k v0 < 14/1000 := by
  unfold k v0
  constructor <;> linarith only [a_sharp.1,a_sharp.2,k0_sharp.1,k0_sharp.2]

theorem pq_bounds : 9/10 < 1-p/q ∧ 1-p/q < 1 := by
  have hp : 0 < p := by linarith only [p_bounds.1]
  have hq : 0 < q := by linarith only [q_bounds.1]
  have hh : p/q < 1/10 := (div_lt_iff₀ hq).mpr (by linarith only [p_bounds.2,q_bounds.1])
  constructor <;> linarith only [hh,div_pos hp hq]

theorem Zref_bounds : 918/1000 < Z v0 l ∧ Z v0 l < 920/1000 := by
  have hq : 0 < q := by linarith only [q_bounds.1]
  have hl : 8/100 < (1+k v0)/q := (lt_div_iff₀ hq).mpr (by linarith only [q_bounds.2,kref_bounds.1])
  have hu : (1+k v0)/q < 81/1000 := (div_lt_iff₀ hq).mpr (by linarith only [q_bounds.1,kref_bounds.2])
  have h₁ := mul_le_mul_of_nonneg_right pq_bounds.1.le (sq_nonneg l)
  have h₂ := mul_le_mul_of_nonneg_right pq_bounds.2.le (sq_nonneg l)
  unfold Z
  constructor <;> nlinarith only [hl,hu,h₁,h₂,l_bounds.1,l_bounds.2]

theorem w0_pos {v : ℝ} (h : vmin ≤ v) : 0 < w0 v := by
  have he : 0 < e := by linarith only [e_bounds.1]
  have hc : 0 < c := by linarith only [c_bounds.1]
  have hd : 0 < d := by linarith only [d_bounds.1]
  have hv : 0 < v-u0 := by linarith only [h,vmin_bounds.1,u0_bounds.2]
  unfold w0
  positivity

theorem F0_bounds : -(1/10) < F0 ∧ F0 ≤ 0 := by
  have hz : 0 < Z v0 l := by linarith only [Zref_bounds.1]
  have hk : 0 < k v0 := by linarith only [kref_bounds.1]
  have hm := Chart.m_pos
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hl
  have hw : (Z v0 l)⁻¹ < 109/100 := by
    rw [←one_div,div_lt_iff₀ hz]
    linarith only [Zref_bounds.1]
  have hq := Real.log_le_log (show (0:ℝ)<(2^7)⁻¹ by norm_num)
    (show (2^7:ℝ)⁻¹ ≤ k v0 by linarith only [kref_bounds.1])
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hq
  have hr : -(1/100) < Real.log (k v0)/Chart.m := (lt_div_iff₀ hm).mpr (by
    linarith only [hq,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Chart.m_bounds.1])
  unfold F0
  constructor
  · linarith only [hl,hw,hr]
  · exact add_nonpos (Real.log_nonpos hz.le (by linarith only [Zref_bounds.2]))
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hk.le (by linarith only [kref_bounds.2])) hm.le)

theorem amt : |F0| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [F0_bounds.1,F0_bounds.2]

end
end Peak75
