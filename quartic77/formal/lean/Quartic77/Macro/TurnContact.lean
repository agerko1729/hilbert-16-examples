import Quartic77.Macro.TurnDomain

/-! # Existence of the two wall contacts and inverse-height comparisons -/
namespace Low77.Turn
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.Contact (xi height)
noncomputable section
variable {u v F r : ℝ}

theorem zero_positive : 0 < Q 0 ∧ 0 < K 0 ∧ -(93/1000:ℝ) ≤ height 0 := by
  have hh : Fine.Fit (Fine.numI 0) 0 := by simpa only [Int.cast_zero] using Fine.numF 0
  have hq := (Fine.QF hh).range 919 920 1000 (by decide +kernel)
  have hk := (Fine.KF hh).range 1 5 10 (by decide +kernel)
  push_cast at hq hk
  have h₁ := (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<919/1000 by norm_num)).trans
    (Real.log_le_log (by norm_num) hq.1)
  have h₂ := (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/10 by norm_num)).trans
    (Real.log_le_log (by norm_num) hk.1)
  refine ⟨by linarith only [hq.1],by linarith only [hk.1],?_⟩
  change _ ≤ Real.log (Q 0) + Real.log (K 0)/Chart.m
  rw [Chart.m_eq]
  linarith only [h₁,h₂]

theorem contact {x₀ : ℝ} (hx : x₀ ∈ region) :
    Good (height x₀) ∧ x true (height x₀) = x₀ := by
  let F := height x₀
  have hf : -95/100 ≤ F ∧ F ≤ -96/1000 := height_range hx
  have h : 2/10^37 < Chart.T-F ∧ Chart.T-F < 32 :=
    ⟨by linarith only [hf.2,T_strong],by linarith only [hf.1,Chart.T_ceiling]⟩
  have hc : Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F) :=
    Center77.Nominal.contacts ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hl : F < height 0 := by linarith only [hf.2,zero_positive.2.2]
  have hm := (hc.inside ⟨zero_positive.1,zero_positive.2.1⟩ (by linarith only [hl])).1
  have hm' : x false F < 0 := lt_of_le_of_ne hm (by
    intro he
    have he' := hc.left
    rw [he] at he'
    linarith only [hl,he'])
  have h₀ := wall_range hx
  have ho : x₀ = x false F ∨ x₀ = x true F :=
    (hc.roots ⟨by linarith only [h₀.1.1],by linarith only [h₀.2.1.1]⟩).mp (by
      rw [sub_sub_cancel])
  have hp := (ho.resolve_left (by linarith only [hm',hx.1])).symm
  exact ⟨⟨hc,hm',by linarith only [hp,hx.1],h⟩,hp⟩

theorem between (hl : u ∈ region) (hr : v ∈ region) (hw : u ≤ v)
    (hf : F ∈ Icc (height v) (height u)) : Good F ∧ x true F ∈ Icc u v := by
  have hb (r : ℝ) (h : r ∈ Icc u v) : r ∈ region := ⟨hl.1.trans h.1,h.2.trans hr.2⟩
  have hc : ContinuousOn height (Icc u v) := by
    intro r h
    have hz := wall_range (hb r h)
    exact (Late77.wall_der (by linarith only [hz.1.1]) (by linarith only [hz.2.1.1])).continuousAt.continuousWithinAt
  obtain ⟨r,hs,he⟩ := intermediate_value_Icc' hw hc hf
  subst F
  have h := contact (hb r hs)
  exact ⟨h.1,h.2.symm ▸ hs⟩

def kAt (F u : ℝ) := Kj F true*(Qj F true/u)^(2789:ℕ)

theorem kAt_eq (h : Good F) (w : ℝ) : kAt F w = weight F / w^Chart.m := by
  have he : (Qj F true)^Chart.m*Kj F true = weight F := h.weight_at true
  rw [kAt,div_pow,← he,EllipseRef77.power_m,EllipseRef77.power_m,
    mul_comm ((Qj F true)^2789),mul_div_assoc]

theorem kAt_pos (h : Good F) (hu : 0 < u) : 0 < kAt F u := by
  rw [kAt_eq h]
  exact div_pos (weight_pos _) (Real.rpow_pos_of_pos hu _)

theorem kAt_anti (h : Good F) (hu : 0 < u) (hr : u ≤ v) : kAt F v ≤ kAt F u := by
  rw [kAt_eq h,kAt_eq h]
  exact div_le_div_of_nonneg_left (weight_pos F).le (Real.rpow_pos_of_pos hu _)
    (Real.rpow_le_rpow hu.le hr Chart.m_pos.le)

theorem kAt_turn (h : Good F) : kAt F (R F) = C true*R F - (C true-1) := by
  rw [kAt_eq h,←crest_weight F,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (R_pos F) _).ne']
  linarith only [crest F]

theorem turn_low (h : Good F) (h₁ : C true*u-(C true-1) ≤ kAt F u) : u ≤ R F := by
  by_contra! hx
  have hd := kAt_anti h (R_pos F) hx.le
  rw [kAt_turn h] at hd
  linarith only [h₁,hd,mul_lt_mul_of_pos_left hx (C_pos true)]

theorem turn_high (h : Good F) (hv : 0 < v)
    (h₂ : kAt F v ≤ C true*v-(C true-1)) : R F ≤ v := by
  by_contra! hx
  have hd := kAt_anti h hv hx.le
  rw [kAt_turn h] at hd
  linarith only [h₂,hd,mul_lt_mul_of_pos_left hx (C_pos true)]

theorem left_low (h : Good F) (hu : u < 0) (he : K u ≤ kAt F (Q u)) : u ≤ x false F := by
  by_contra! hx
  have hs : u ∈ Ioo (x false F) (x true F) := ⟨hx,by linarith only [hu,h.right]⟩
  obtain ⟨hq,hk⟩ := h.contacts.pos (Ioo_subset_Icc_self hs)
  have hh := h.contacts.above hs
  rw [sub_sub_cancel] at hh
  have hd := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hh Chart.m_pos)
  change weight F < weight (height u) at hd
  rw [←heightW_eq hq hk] at hd
  rw [kAt_eq h,le_div_iff₀ (Real.rpow_pos_of_pos hq _)] at he
  exact (not_lt_of_ge (by unfold heightW; rwa [mul_comm])) hd

theorem left_high (h : Good F) (hq : 0 < Q v)
    (he : kAt F (Q v) ≤ K v) : x false F ≤ v := by
  have hk := (kAt_pos h hq).trans_le he
  have hr : F ≤ height v := by
    apply le_of_mul_le_mul_left _ Chart.m_pos
    apply Real.exp_le_exp.mp
    change weight F ≤ weight (height v)
    rw [←heightW_eq hq hk,heightW,mul_comm]
    rwa [kAt_eq h,div_le_iff₀ (Real.rpow_pos_of_pos hq _)] at he
  exact (h.contacts.inside ⟨hq,hk⟩ (by linarith only [hr])).1

end
end Low77.Turn
