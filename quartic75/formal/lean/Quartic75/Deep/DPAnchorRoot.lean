import Quartic75.Deep.DPAnchorBox
import Quartic75.Deep.DPContactSlope
import Quartic75.Deep.DPGeometry

/-! # Identification of both contacts from their local brackets -/
namespace DeepChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false

variable {l a b u v tol s : ℝ}
local notation "F₀" => Dyadic.Contact.height

private theorem roots (P : Anchor l a b u v tol) :
    Center75.Nominal.Contacts (h l) (x false l) (x true l) ∧
    x false l ∈ box a tol ∧ x true l ∈ box b tol := by
  have qa (t : ℝ) (ht : t ∈ box a tol) : 0 < Q t :=
    lt_of_lt_of_le (by norm_num) (Q_both (P.left_box ht).2.1).1
  have qb (t : ℝ) (ht : t ∈ box b tol) : 0 < Q t :=
    lt_of_lt_of_le (by norm_num) (Q_both (P.right_box ht).2.1).1
  have kb (t : ℝ) (ht : t ∈ box b tol) : 0 < K t :=
    lt_trans (by norm_num) (P.right_box ht).2.2.1
  have ha (t : ℝ) (ht : t ∈ box a tol) : DifferentiableAt ℝ F₀ t :=
    (wall_der (qa t ht) (P.left_box ht).2.2).differentiableAt
  have hb (t : ℝ) (ht : t ∈ box b tol) : DifferentiableAt ℝ F₀ t :=
    (wall_der (qb t ht) (kb t ht)).differentiableAt
  have hda (t : ℝ) (ht : t ∈ box a tol) : 1/10 ≤ deriv F₀ t :=
    left_df (Ioo_subset_Icc_self (P.left_box ht).1) (P.left_box ht).2.2
  have hdb (t : ℝ) (ht : t ∈ box b tol) : 1/10 ≤ deriv (-F₀) t := by
    rw [((hb t ht).hasDerivAt.neg).deriv]
    linarith only [right_df (Ioo_subset_Icc_self (P.right_box ht).1) (kb t ht)]
  have he : |(-F₀) b - (-(Chart.T-h l))| ≤ 4*tol := by
    rw [Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact P.right_height
  obtain ⟨c,hc,hc'⟩ := bracket P.tol_pos P.left_height ha hda
  obtain ⟨d,hd,hd'⟩ := bracket P.tol_pos he (fun t ht => (hb t ht).neg) hdb
  have hxi := Dyadic.ChordForm.xi_range
  have hm : Center75.Nominal.Contacts (h l) c d := {
    a_lt := by
      change c < Dyadic.Contact.xi
      linarith only [(P.left_box hc).1.2,hxi.1]
    b_gt := by
      change Dyadic.Contact.xi < d
      linarith only [(P.right_box hd).1.1,hxi.2]
    apos := ⟨qa c hc,(P.left_box hc).2.2⟩
    bpos := ⟨qb d hd,kb d hd⟩
    left := hc'
    right := neg_inj.mp hd' }
  have ha' : x false l = c := congrArg Prod.fst hm.endpoints
  have hb' : x true l = d := congrArg Prod.snd hm.endpoints
  rw [ha',hb']
  exact ⟨hm,hc,hd⟩

theorem a_close (P : Anchor l a b u v tol) : |a - x false l| ≤ 100*tol :=
  box_dist P.roots.2.1

theorem b_close (P : Anchor l a b u v tol) : |b - x true l| ≤ 100*tol :=
  box_dist P.roots.2.2

theorem u_close (P : Anchor l a b u v tol) : |u - y false l| ≤ 10^5*tol :=
  P.y_error (P.left_box (box_mem P.tol_pos a)).2.1 (P.left_box P.roots.2.1).2.1
    P.roots.2.1 P.lower.1.le P.la

theorem v_close (P : Anchor l a b u v tol) : |v - y true l| ≤ 10^5*tol :=
  P.y_error (P.right_box (box_mem P.tol_pos b)).2.1 (P.right_box P.roots.2.2).2.1
    P.roots.2.2 (by linarith only [P.upper.1]) P.lb

theorem close (P : Anchor l a b u v tol) :
    |a-x false l| ≤ 100*tol ∧ |b-x true l| ≤ 100*tol ∧
    |u-y false l| ≤ 10^5*tol ∧ |v-y true l| ≤ 10^5*tol :=
  ⟨P.a_close,P.b_close,P.u_close,P.v_close⟩

theorem good (P : Anchor l a b u v tol) : Good l where
  contacts := P.roots.1
  left := (P.left_box P.roots.2.1).1
  right := (P.right_box P.roots.2.2).1
  rightK := (P.right_box P.roots.2.2).2.2
  small := ⟨by linarith only [P.small.1], by linarith only [P.small.2]⟩
  scale := P.scale
  turn := P.turn
  lower := by linarith only [P.lower.1, P.tol_le, (abs_le.mp P.u_close).2]
  order := by
    linarith only [P.lower.2, P.upper.1, P.tol_le, (abs_le.mp P.u_close).1, (abs_le.mp P.v_close).2]
  upper := by linarith only [P.upper.2, P.tol_le, (abs_le.mp P.v_close).1]

theorem inside (P : Anchor l a b u v tol) (hs : |s| ≤ v) : Inside l s where
  turn := P.turn
  scale := P.scale
  range := by linarith only [hs,P.upper.2]
  kval := by
    rw [k, div_lt_iff₀ (J_pos s)]
    have hd := J_anti hs (by linarith only [P.upper.2])
    have h₁ := mul_le_mul_of_nonneg_left (show tol ≤ 1/1000 by linarith only [P.tol_le]) (tau_pos l).le
    have h₂ := mul_le_mul_of_nonneg_right P.rightK.2.le (J_pos v).le
    linarith only [hd,h₁,h₂,(abs_le.mp P.kb).1,J_pos v]

theorem inside_max (P : Anchor l a b u v tol) (hs : |s| ≤ max v (y true l)) : Inside l s :=
  (le_max_iff.mp hs).elim P.inside P.good.inside

#print axioms close
#print axioms good
#print axioms inside_max

end
end DeepChord.Anchor
