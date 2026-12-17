import Quartic75.Deep.DPAnchorNest

/-!
# Geometry throughout a bracket of logarithmic turns

The endpoint contacts bound every intermediate contact. On each
wall branch Q is monotone. The turn radius changes so little
that the endpoint margins in the radical coordinates persist.
-/
namespace DeepChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l t u : ℝ}

theorem Good.window (P : Good l) (R : Good u)
    (hl : y true l ≤ 54995/100000) (hu : 24/10000 ≤ y false u) (ht : t ∈ Icc l u) :
    Good t := by
  obtain ⟨hc,ha,hb⟩ := P.between R ht
  have hleft := And.intro (P.left.1.trans_le ha.1) (ha.2.trans_lt R.left.2)
  have hright := And.intro (R.right.1.trans_le hb.1) (hb.2.trans_lt P.right.2)
  have hK₁ := K_decreasing.antitoneOn (Ioo_subset_Icc_self hright) (Ioo_subset_Icc_self P.right) hb.2
  have hK₂ := K_decreasing.antitoneOn (Ioo_subset_Icc_self R.right) (Ioo_subset_Icc_self hright) hb.1
  have hτ₁ : tau l ≤ tau t := Real.exp_le_exp.mpr ht.1
  have hτ₂ : tau t ≤ tau u := Real.exp_le_exp.mpr ht.2
  have hr₁ := r_mono ht.1
  have hr₂ := r_mono ht.2
  have hr : 0 < r t := by linarith only [hr₁,P.turn.1]
  have hd := P.r_diff R
  have hL : (2/1000:ℝ)^2 < 1 - Q (x false t)/r t := by
    have hq := Q_left_mono ha.2 (by linarith only [R.left.2])
    rw [← R.z_end false, z] at hq
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu 2)
      (show 0 ≤ r u by linarith only [R.turn.1])
    have hv : Q (x false t)/r t < 1-(2/1000:ℝ)^2 := by
      apply (div_lt_iff₀ hr).mpr
      linarith only [hq,hh,R.turn.1,hr₁,hr₂,hd]
    linarith only [hv]
  have hR : 1 - Q (x true t)/r t < (55/100:ℝ)^2 := by
    have hq := Q_right_anti hb.2 (by linarith only [hright.1])
    rw [← P.z_end true, z] at hq
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ y true l from Real.sqrt_nonneg _) hl 2)
      (show 0 ≤ r l by linarith only [P.turn.1])
    have hv : 1-(55/100:ℝ)^2 < Q (x true t)/r t := by
      apply (lt_div_iff₀ hr).mpr
      linarith only [hq,hh,P.turn.1,hr₁,hr₂,hd]
    linarith only [hv]
  have ho : Q (x true t) < Q (x false t) := by
    simp only [Q, Dyadic.Contact.Q, Chart.Q_formula]
    nlinarith only [hleft.1,hleft.2,hright.1]
  have hj : 0 ≤ 1 - Q (x false t)/r t := by linarith only [hL]
  have hk : 1 - Q (x false t)/r t < 1 - Q (x true t)/r t :=
    sub_lt_sub_left (div_lt_div_of_pos_right ho hr) _
  exact {
    contacts := hc
    left := hleft
    right := hright
    rightK := ⟨P.rightK.1.trans_le hK₁, hK₂.trans_lt R.rightK.2⟩
    scale := hτ₂.trans_lt R.scale
    turn := ⟨P.turn.1.trans_le hr₁,hr₂.trans_lt R.turn.2⟩
    lower := (Real.lt_sqrt (by norm_num)).mpr hL
    order := Real.sqrt_lt_sqrt hj hk
    upper := (Real.sqrt_lt' (by norm_num)).mpr hR
    small := ⟨P.small.1.trans_le hτ₁,hτ₂.trans_lt R.small.2⟩ }

/-- Accurate anchors at both ends suffice independently of
the width of the bracket in the logarithmic coordinate. -/
theorem Anchor.window {a₀ b₀ u₀ v₀ tol₀ a₁ b₁ u₁ v₁ tol₁ : ℝ}
    (P : Anchor l a₀ b₀ u₀ v₀ tol₀) (R : Anchor u a₁ b₁ u₁ v₁ tol₁) (ht : t ∈ Icc l u) :
    Good t := by
  apply P.good.window R.good _ _ ht
  · linarith only [P.upper.2,P.tol_le,(abs_le.mp P.v_close).1]
  · linarith only [R.lower.1,R.tol_le,(abs_le.mp R.u_close).2]

#print axioms Good.window
#print axioms Anchor.window

end
end DeepChord
