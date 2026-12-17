import Quartic75.Exterior.PEContactBranches

/-! # Differentiability and openness of the earlier peak charts -/
namespace PeakEarly.Good
noncomputable section
open Quartic75 Set Filter
open scoped Topology
open PKChord.Move (gap det)
set_option autoImplicit false
variable {F : ℝ} (ht : Good F)
include ht

theorem a_smooth : ContDiffAt ℝ 2 a F := (Locate.turns ht).first
theorem a_der : HasDerivAt a (turnRate (a F)) F := (Locate.turns ht).d1

theorem b_smooth : ContDiffAt ℝ 2 b F := (Locate.turns ht).second
theorem b_der : HasDerivAt b (turnRate (b F)) F := (Locate.turns ht).d2

theorem l_smooth : ContDiffAt ℝ 2 l F := (Locate.walls ht).first
theorem l_der : HasDerivAt l (wallRate (l F)) F := (Locate.walls ht).d1

theorem r_smooth : ContDiffAt ℝ 2 r F := (Locate.walls ht).second
theorem r_der : HasDerivAt r (wallRate (r F)) F := (Locate.walls ht).d2

theorem eventually : ∀ᶠ t in 𝓝 F, Good t := by
  have ca := ht.a_der.continuousAt
  have cb := ht.b_der.continuousAt
  have cl := ht.l_der.continuousAt
  have cr := ht.r_der.continuousAt
  have cz : ContinuousAt Z F := (LateChord.Wall.qd (l F)).continuousAt.comp cl
  have cy : ContinuousAt Y F := (LateChord.Wall.qd (r F)).continuousAt.comp cr
  filter_upwards [(Locate.turns ht).near,(Locate.walls ht).near,
    ca.eventually (lt_mem_nhds ht.small),ca.eventually_lt cz ht.lower,
    cz.eventually (gt_mem_nhds ht.zl),cy.eventually (lt_mem_nhds ht.yr),cy.eventually_lt cb ht.upper,
    cl.eventually (Ioo_mem_nhds ht.left.1 ht.left.2),cr.eventually (Ioo_mem_nhds ht.right.1 ht.right.2),
    cb.eventually (Ioo_mem_nhds ht.crest.1 ht.crest.2)] with v ha hc hs hl hz hy hu hv hr hb
  exact ⟨ha,hc,hs,hl,hz,hy,hu,hv,hr,hb⟩

theorem b_gap : |deriv b F| ≤ 10^5*(A-b F) := by
  have hp := sub_pos.mpr ht.crest.2
  have he : 1 ≤ |det (b F)| := by linarith only [Locate.b_upper ht,neg_le_abs (det (b F))]
  have hm : Chart.m * q ≤ 10^5 :=
    (mul_le_mul Chart.m_bounds.2.le Peak75.q_bounds.2.le Peak75.Coords.q_pos.le (by norm_num)).trans
      (by norm_num)
  have hh := mul_le_mul hm (ht.crest.2.trans Locate.crest.2).le (Locate.pos_b ht).le (by norm_num)
  rw [ht.b_der.deriv,turnRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos (Locate.pos_gap ht.crest.2),abs_of_pos (Locate.pos_b ht),
    div_le_iff₀ (lt_of_lt_of_le zero_lt_one he),Locate.gap_eq]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_left he hp.le]

theorem b_bound : |deriv b F| ≤ 1/10^95 := by linarith only [ht.b_gap,ht.crest.1]

theorem a_bound : |deriv a F| ≤ 2 := by
  have ha := Locate.a_lower ht
  have hi := Locate.pos_gap (ht.turns.order.trans ht.crest.2)
  have hp : 0 < det (a F) := lt_of_lt_of_le zero_lt_one ha.1
  rw [ht.a_der.deriv,turnRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hi,abs_of_pos (Locate.pos_a ht),abs_of_pos hp,div_le_iff₀ hp]
  exact (mul_le_of_le_one_right (mul_pos Chart.m_pos hi).le
    (by linarith only [ht.lower,ht.zl])).trans ha.2

theorem l_bound : |deriv l F| ≤ 2 := by
  have ha := Locate.l_upper ht
  have hi : K (l F) < 0 := ht.contacts.left.2
  have hq : 0 < Q (l F) := ht.contacts.left.1
  have hp : PKChord.den (l F) < 0 := by linarith only [ha.1]
  rw [ht.l_der.deriv,wallRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hq,abs_of_neg hi,abs_of_neg hp,div_le_iff₀ (neg_pos.mpr hp)]
  have hs : Q (l F) ≤ 1 := (Locate.ql (Ioo_subset_Icc_self ht.left)).2.le
  linarith only [ha.2,mul_le_mul_of_nonneg_left hs (mul_nonneg Chart.m_pos.le (neg_nonneg.mpr hi.le))]

theorem r_bound : |deriv r F| ≤ 1/10^80 := by
  have ha := Locate.r_lower ht
  have hi : K (r F) < 0 := ht.contacts.right.2
  have hq : 0 < Q (r F) := ht.contacts.right.1
  have hp : 0 < PKChord.den (r F) := lt_of_lt_of_le zero_lt_one ha
  rw [ht.r_der.deriv,wallRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hq,abs_of_neg hi,abs_of_pos hp,div_le_iff₀ hp]
  have hh := mul_le_mul Chart.m_bounds.2.le (Locate.qr (Ioo_subset_Icc_self ht.right)).2.le hq.le (by norm_num)
  have hu := mul_le_mul hh (Locate.kr (Ioo_subset_Icc_self ht.right)).2 (neg_nonneg.mpr hi.le) (by norm_num)
  linarith only [hu,ha]

end
end PeakEarly.Good
