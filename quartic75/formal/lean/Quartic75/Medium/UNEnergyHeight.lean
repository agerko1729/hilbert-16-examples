import Quartic75.Medium.UNEnergyCtrl
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Separation of the relevant levels from the tile boundary and the center -/
namespace Mid75.Upper.Energy
noncomputable section
open Quartic75 Mid75.Upper.Geom
open Mid75.Geom (pc cc ec prod plus sq)

private theorem log_floor {x s : ℝ} (hs : 0 < s) (h : s ≤ x) :
    1-1/s ≤ Real.log x := by
  have hp := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  simp only [one_div,Real.log_inv] at hp ⊢
  linarith only [hp,Real.log_le_log hs h]

private theorem K_base : 1/4 ≤ Chart.K 0 (-Data.d) := by
  have hd : |(Data.d:ℝ)| ≤ 258/1000 := by
    rw [abs_of_pos (by linarith only [Chart.d_bounds.1])]
    exact Chart.d_bounds.2.le
  have hq : |(Data.q:ℝ)| ≤ 1254/100 := by
    rw [abs_of_pos (by linarith only [Chart.q_bounds.1])]
    exact Chart.q_bounds.2.le
  have h := (le_abs_self _).trans (plus (prod pc (sq (prod ec hd))) (prod hq (sq (prod cc hd))))
  unfold Chart.K Aux.K Aux.U Aux.W
  linarith only [h]

theorem T_floor : -738/10000 ≤ Chart.T := by
  have hq := log_floor (by norm_num) Chart.wall_at_zero.1.le
  have hk : -(14/10) ≤ Real.log (Chart.K 0 (-Data.d)) := by
    have h := Real.log_le_log (by norm_num) K_base
    rw [show (1/4:ℝ) = ((2:ℝ)^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow] at h
    have h₂ : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
    simp only [Nat.cast_ofNat] at h
    linarith only [h,h₂]
  have hk' : -(191/10^5) ≤ Real.log (Chart.K 0 (-Data.d))/Chart.m :=
    (le_div_iff₀ Chart.m_pos).mpr (by linarith only [hk,Chart.m_bounds.1])
  linarith only [hq,hk',Chart.T_lower]

theorem T_ceiling : Chart.T ≤ -6/100 := by
  rw [← Dyadic.Contact.xi_height,Dyadic.Contact.height]
  have hk := Real.log_nonpos Dyadic.Contact.xi_K.le (Chart.K_upper _ _)
  have hq := Real.log_le_sub_one_of_pos Dyadic.Contact.xi_Q
  have h : Dyadic.Contact.Q xi ≤ 94/100 := by
    rw [Dyadic.Contact.Q,Chart.Q_formula]
    nlinarith only [sq_nonneg xi,Chart.d_bounds.1]
  unfold xi at h
  linarith only [h,hq,div_nonpos_of_nonpos_of_nonneg hk Chart.m_pos.le]

variable {b : Bool} {X t : ℝ}

theorem B_tile (h : B b X t ≤ 42) : (point X t).1^2+(point X t).2^2 ≤ 74/1000 := by
  have hf := (div_le_iff₀ (pow_pos a_pos 2)).mp h
  have hf' : -739/10000 ≤ F b X t := by
    have ha := pow_le_pow_left₀ a_pos.le a_bounds.2.le 2
    linarith only [hf,ha,T_floor]
  have hk : Real.log (max (2/100) (L b X t))/Chart.m ≤ 1/10^5 := by
    apply (div_le_iff₀ Chart.m_pos).mpr
    have hk' : max (2/100) (L b X t) ≤ 1+1/1000 := max_le (by norm_num) (L_upper b X t)
    have hp : 0 < max (2/100) (L b X t) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    linarith only [hk',Real.log_le_sub_one_of_pos hp,Chart.m_bounds.1]
  have hq : 0 < max (91/100) (Z X t) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [F_formula] at hf'
  have hr := Real.log_le_sub_one_of_pos hq
  have hh : 926/1000 ≤ max (91/100) (Z X t) := by linarith only [hr,hk,hf']
  rw [le_max_iff] at hh
  rcases hh with hh|hh
  · norm_num at hh
  · rw [Qid] at hh
    linarith

theorem B_center (hX : |X| ≤ 1/100) (hl : 23/100 ≤ t) (hu : t ≤ 27/100) :
    B b X t ≤ -1 := by
  have hr : (point X t).1^2+(point X t).2^2 ≤ 1/100 := by
    have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
    have hx : |xi+X| ≤ 2/100 := abs_le.mpr ⟨by linarith [(abs_le.mp hX).1],by linarith [(abs_le.mp hX).2]⟩
    have hy : |-(Data.d:ℝ)+t| ≤ 3/100 := abs_le.mpr
      ⟨by linarith only [hl,Chart.d_bounds.2],by linarith only [hu,Chart.d_bounds.1]⟩
    exact ((le_abs_self _).trans (plus (sq hx) (sq hy))).trans (by norm_num)
  have ht : tile X t := hr.trans (by norm_num)
  have hq : 99/100 ≤ Z X t := by rw [Qid]; linarith only [hr]
  have hk : 8/10 ≤ L b X t := by
    unfold Z Aux.Q at hq
    linarith only [hq,L_lower (b:=b) ht]
  have hk' : -1/1000 ≤ Real.log (L b X t)/Chart.m := by
    apply (le_div_iff₀ Chart.m_pos).mpr
    linarith only [log_floor (by norm_num) hk,Chart.m_bounds.1]
  unfold B
  rw [F_eq ht]
  apply (div_le_iff₀ (pow_pos a_pos _)).mpr
  have ha := pow_le_pow_left₀ a_pos.le a_bounds.2.le 2
  linarith only [T_ceiling,log_floor (by norm_num) hq,hk',ha]

theorem B_wall (h : tile X 0) : 0 ≤ B false X 0 := by
  have ⟨hq,hk,hf⟩ := unclip h
  simp only [point,add_zero] at hq hk hf
  have hh := Dyadic.Contact.majorant Dyadic.Contact.xi_Q Dyadic.Contact.xi_K
    Dyadic.Contact.xi_stationary hq hk
  have hp : 0 < 1/Dyadic.Contact.Q xi +
      Dyadic.Contact.a/(Dyadic.Contact.K xi * Chart.m) :=
    add_pos (one_div_pos.mpr Dyadic.Contact.xi_Q)
      (div_pos Dyadic.Contact.a_pos (mul_pos Dyadic.Contact.xi_K Chart.m_pos))
  rw [Dyadic.Contact.xi_height] at hh
  unfold B
  apply div_nonneg _ (sq_nonneg _)
  rw [hf,sub_nonneg]
  exact hh.trans (sub_le_self _ (mul_nonneg (sq_nonneg _) hp.le))

#print axioms B_tile
#print axioms B_center
#print axioms B_wall
end
end Mid75.Upper.Energy
