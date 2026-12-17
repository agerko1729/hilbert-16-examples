import Quartic75.Exterior.PKData

/-! # Interpolation of Q between the turning points -/
namespace PKChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem H_der (s : ℝ) : HasDerivAt H (6*t s) s := by
  apply (((hasDerivAt_id' s).pow 2).mul (((hasDerivAt_id' s).const_mul 2).const_sub 3)).congr_deriv
  norm_num [t]
  ring

theorem H_mono : StrictMonoOn H I := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold H; fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(H_der _).deriv]
  exact mul_pos (by norm_num) (mul_pos hx.1 (sub_pos.mpr hx.2))

theorem t_nn (hs : s ∈ I) : 0 ≤ t s := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
theorem t_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < t s := mul_pos hs.1 (sub_pos.mpr hs.2)
theorem t_bound (s : ℝ) : t s ≤ 1/4 := by unfold t; nlinarith only [sq_nonneg (s-1/2)]

theorem H_range (hs : s ∈ I) : s^2 ≤ H s ∧ (1-s)^2 ≤ 1-H s := by
  unfold H
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg s)]
  · linarith only [mul_nonneg hs.1 (sq_nonneg (1-s))]

theorem H_mem (hs : s ∈ I) : H s ∈ I := by
  obtain ⟨hl,hu⟩ := H_range hs
  exact ⟨(sq_nonneg _).trans hl,sub_nonneg.mp ((sq_nonneg _).trans hu)⟩

theorem zz_zero (b a : ℝ) : zz b a 0 = b := by unfold zz H; ring
theorem zz_one (b a : ℝ) : zz b a 1 = a := by unfold zz H; ring
theorem z_zero (l : ℝ) : z l 0 = b l := zz_zero _ _
theorem z_one (l : ℝ) : z l 1 = a l := zz_one _ _

theorem zz_der (b a s : ℝ) : HasDerivAt (zz b a) (-6*(b-a)*t s) s := by
  apply (((H_der s).const_mul (b-a)).const_sub b).congr_deriv
  ring

theorem z_der (l s : ℝ) : HasDerivAt (z l) (-6*(b l-a l)*t s) s := zz_der _ _ s

theorem zz_anti {b a : ℝ} (h : a < b) : StrictAntiOn (zz b a) I :=
  fun _ hi _ hj hij => sub_lt_sub_left (mul_lt_mul_of_pos_left
    (H_mono hi hj hij) (sub_pos.mpr h)) _

theorem zz_mem {b a : ℝ} (h : a ≤ b) (hs : s ∈ I) : zz b a s ∈ Icc a b := by
  obtain ⟨hl,hu⟩ := H_mem hs
  unfold zz
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)],
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr h) hl)⟩

theorem JJ_pos (b a s : ℝ) : 0 < JJ b a s := Real.exp_pos _
theorem JJ_zero (b a : ℝ) : JJ b a 0 = 1 := by simp [JJ,zz_zero]
theorem J_zero (l : ℝ) : J l 0 = 1 := JJ_zero _ _

theorem JJ_anti {b a : ℝ} (ha : 0 < a) (hb : a < b) : AntitoneOn (JJ b a) I := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log
    (ha.trans_le (zz_mem hb.le hy).1) ((zz_anti hb).antitoneOn hx hy hxy)) _) Chart.m_pos.le

theorem JJ_der {b a s : ℝ} (hz : 0 < zz b a s) :
    HasDerivAt (JJ b a) (-6*Chart.m*(b-a)*t s*JJ b a s/zz b a s) s := by
  apply (((((zz_der b a s).log hz.ne').sub_const (Real.log b)).const_mul Chart.m).exp).congr_deriv
  unfold JJ
  ring

theorem kAt_eq (l s : ℝ) : Peak75.Nominal.kAt (F l) (z l s) = k l s := by
  unfold Peak75.Nominal.kAt k J JJ F z tau LateChord.tau
  rw [← Real.exp_sub]
  congr 1
  field_simp [Chart.m_pos.ne']
  ring

namespace Good

theorem y_size (ht : Good l) (i : Bool) : 2/100 < y i l ∧ y i l < 97/100 := by
  cases i
  · exact ⟨ht.lower.trans ht.order,ht.upper⟩
  · exact ⟨ht.lower,ht.order.trans ht.upper⟩

theorem y_mem (ht : Good l) (i : Bool) : y i l ∈ I := by
  obtain ⟨hl,hu⟩ := ht.y_size i
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem z_mem (ht : Good l) (hs : s ∈ I) : z l s ∈ Icc (a l) (b l) :=
  zz_mem ht.turns.order.le hs

theorem z_bounds (ht : Good l) (hs : s ∈ I) : 82/100 < z l s ∧ z l s < 921/1000 :=
  ⟨ht.low.1.trans_le (ht.z_mem hs).1,(ht.z_mem hs).2.trans_lt ht.turn.2⟩

theorem z_pos (ht : Good l) (hs : s ∈ I) : 0 < z l s := ht.turns.pos.trans_le (ht.z_mem hs).1

theorem J_anti (ht : Good l) : AntitoneOn (J l) I := JJ_anti ht.turns.pos ht.turns.order

theorem J_le_one (ht : Good l) (hs : s ∈ I) : J l s ≤ 1 := by
  rw [← J_zero l]
  exact ht.J_anti (by norm_num) hs hs.1

theorem k_end (ht : Good l) (i : Bool) : k l (y i l) = -K (x i l) := by
  have he : Real.log (Q (x i l)) + Real.log (K (x i l))/Chart.m = F l := by
    cases i
    · exact ht.contacts.lo
    · exact ht.contacts.hi
  have hn : K (x i l) < 0 := by
    cases i
    · exact ht.contacts.left.2
    · exact ht.contacts.right.2
  rw [← kAt_eq, ht.marks, Peak75.Nominal.kAt, ← he, add_sub_cancel_left,
    mul_div_cancel₀ _ Chart.m_pos.ne',← Real.log_neg_eq_log,Real.exp_log (neg_pos.mpr hn)]

theorem k_one (ht : Good l) : k l 1 = kappa l := by
  rw [← kAt_eq,z_one,← ht.turns.lo]
  rfl

theorem k_mem (ht : Good l) (hs : s ∈ I) : tau l ≤ k l s ∧ k l s ≤ kappa l := by
  constructor
  · exact (le_div_iff₀ (J_pos _ _)).mpr (mul_le_of_le_one_right (tau_pos _).le (ht.J_le_one hs))
  · rw [← ht.k_one]
    exact div_le_div_of_nonneg_left (tau_pos _).le (J_pos _ _) (ht.J_anti hs (by norm_num) hs.2)

theorem k_bound (ht : Good l) (hs : s ∈ I) : k l s ≤ 13/10 :=
  (ht.k_mem hs).2.trans ht.kleft.2.le

end Good
end
end PKChord
