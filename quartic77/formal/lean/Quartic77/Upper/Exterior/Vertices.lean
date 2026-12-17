import Quartic77.Upper.Exterior.Maxima

/-! # Existence of both vertices at every strictly lower height -/
namespace Peak77.Nominal
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F u a b c : ℝ}

private theorem two {f : ℝ → ℝ} (hf : Continuous f) (hab : a < b) (hbc : b < c)
    (hl : f a < u) (hm : u < f b) (hr : f c < u) :
    ∃ l r, a < l ∧ l < b ∧ b < r ∧ r < c ∧ f l = u ∧ f r = u := by
  obtain ⟨l,⟨h₁,h₂⟩,h₅⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨hl.le,hm.le⟩
  obtain ⟨r,⟨h₃,h₄⟩,h₆⟩ := intermediate_value_Icc' hbc.le hf.continuousOn ⟨hr.le,hm.le⟩
  exact ⟨l,r,h₁.lt_of_ne (fun h => hl.ne (h ▸ h₅)),h₂.lt_of_ne (fun h => hm.ne' (h ▸ h₅)),
    h₃.lt_of_ne (fun h => hm.ne' (h ▸ h₆)),h₄.lt_of_ne (fun h => hr.ne (h ▸ h₆)),h₅,h₆⟩

theorem exists_turns (h : Whole.height F < Whole.B Whole.C) :
    ∃ l r, Turns F l r := by
  have hf : Continuous Whole.B := by unfold Whole.B; fun_prop
  have h₁ : Whole.B 0 < Whole.height F := by simpa [Whole.B] using Whole.height_pos F
  have h₂ : Whole.B Whole.A < Whole.height F := by simpa [Whole.B] using Whole.height_pos F
  obtain ⟨l,r,hl,hu,hv,_,he,ht⟩ := two hf Whole.Cpos Whole.CA h₁ h h₂
  exact ⟨l,r,hl,hu.trans hv,(Whole.turn_iff hl).mpr he,(Whole.turn_iff (Whole.Cpos.trans hv)).mpr ht⟩

def wallH (u : ℝ) := (max 0 (Q u))^2789 * (-Kcut u)

theorem wallH_eq (hq : 0 < Q u) (hk : Kcut u < 0) :
    wallH u = Real.exp (Chart.m * Contact.height u) := by
  rw [wallH,max_eq_right hq.le,Contact.height,mul_add,mul_div_cancel₀ _ Chart.m_pos.ne',
    Real.exp_add,Whole.exp_pow,Real.exp_log hq,←Real.log_neg_eq_log (Kcut u),Real.exp_log (neg_pos.mpr hk)]

theorem wallH_spec (he : wallH u = Real.exp (Chart.m*F)) :
    (0 < Q u ∧ Kcut u < 0) ∧ Contact.height u = F := by
  have hp : 0 < wallH u := he.symm ▸ Real.exp_pos _
  have hq : 0 < Q u := by
    by_contra! hz
    simp [wallH,max_eq_left hz] at hp
  have hk : Kcut u < 0 :=
    neg_pos.mp (pos_of_mul_pos_right hp (pow_nonneg (le_max_left _ _) _))
  rw [wallH_eq hq hk] at he
  exact ⟨⟨hq,hk⟩,mul_left_cancel₀ Chart.m_pos.ne' (Real.exp_injective he)⟩

private theorem wallH_cont : Continuous wallH :=
  ((continuous_const.max (continuous_iff_continuousAt.mpr (fun u =>
    (Late77.Wall.qd u).continuousAt))).pow _).mul
      (continuous_iff_continuousAt.mpr (fun u => (Late77.Wall.kd u).continuousAt)).neg

private theorem wallH_ends {s : ℝ} (he : s^2 = 1) : wallH s = 0 := by
  have h : Q s ≤ 0 := by change Late77.Q s ≤ 0;rw [Low77.Q_eq,he]; linarith only [sq_nonneg (Data.d:ℝ)]
  simp [wallH,max_eq_left h]

private theorem wallH_middle : wallH 0 ≤ 0 := by
  have hk : 0 ≤ Kcut 0 := by
    change 0 ≤ Late77.K 0
    rw [Low77.K_split]
    apply mul_nonneg (mul_nonneg Contact.a_pos.le _) _
    · linarith only [Low77.ep_left.2]
    · linarith only [Low77.ep_right.1]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_max_left _ _) _) (neg_nonpos.mpr hk)

private theorem in_wall (hq : 0 < Q u) : -1 < u ∧ u < 1 := by
  change 0 < Late77.Q u at hq
  rw [Low77.Q_eq] at hq
  constructor <;> nlinarith only [hq,sq_nonneg (Data.d:ℝ)]

theorem exists_negative (hq : 0 < Q u) (hk : Kcut u < 0) (hu : u < 0)
    (h : F < Contact.height u) : ∃ l r, Contacts F l r ∧ l < u ∧ u < r := by
  have hp := Real.exp_pos (Chart.m*F)
  have hm := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h Chart.m_pos)
  rw [←wallH_eq hq hk] at hm
  have hl := wallH_ends (s:= -1) (by norm_num)
  obtain ⟨l,r,_,he,hr,hs,hl',hr'⟩ := two wallH_cont (in_wall hq).1 hu
    (hl.trans_lt hp) hm (wallH_middle.trans_lt hp)
  obtain ⟨ha,hb⟩ := wallH_spec hl'
  obtain ⟨hc,hd⟩ := wallH_spec hr'
  exact ⟨l,r,⟨he.trans hr,hs,ha,hc,hb,hd⟩,he,hr⟩

theorem exists_positive (hq : 0 < Q u) (hk : Kcut u < 0) (hu : 0 < u)
    (h : F < Contact.height u) : ∃ l r, Positive F l r ∧ l < u ∧ u < r := by
  have hp := Real.exp_pos (Chart.m*F)
  have hm := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h Chart.m_pos)
  rw [←wallH_eq hq hk] at hm
  have hr := wallH_ends (s:=1) (by norm_num)
  obtain ⟨l,r,hs,he,hr,_,hl',hr'⟩ := two wallH_cont hu (in_wall hq).2
    (wallH_middle.trans_lt hp) hm (hr.trans_lt hp)
  obtain ⟨ha,hb⟩ := wallH_spec hl'
  obtain ⟨hc,hd⟩ := wallH_spec hr'
  exact ⟨l,r,⟨he.trans hr,hs,ha,hc,hb,hd⟩,he,hr⟩

end
end Peak77.Nominal
