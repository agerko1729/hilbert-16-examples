import Quartic75.Deep.DPContactBase

/-! # Wall slopes with the small conic denominator removed -/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set
set_option autoImplicit false
variable {t l : ℝ}
local notation "J" => Icc (-117/1000:ℝ) (541/1000)
local notation "q" => (Data.q:ℝ)

export LateChord (slope wall_der left_df)

namespace Wall
export LateChord.Wall (qd kd sl speed h_der')

theorem qsmall (ht : t ∈ J) : |Q' t| ≤ 2 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem ksmall (ht : t ∈ J) : |K' t| ≤ 5 := by
  unfold K'
  have hl := mul_le_mul_of_nonneg_left ht.1 Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left ht.2 Contact.a_pos.le
  exact abs_le.mpr ⟨by linarith only [hu,MidChord.Wall.a_bound,MidChord.Wall.b_bound.1],
    by linarith only [hl,MidChord.Wall.a_bound,MidChord.Wall.b_bound.2]⟩

theorem Qp (ht : t ∈ J) : 0 < Q t := lt_of_lt_of_le (by norm_num) (Q_both ht).1

theorem sr (ht : t ∈ Icc (537/1000:ℝ) (541/1000)) :
    slope t ≤ -(1 + 100*K t) := by
  have hm : t ∈ J := ⟨by linarith only [ht.1],ht.2⟩
  have hl : K' t ≤ 5 := le_of_abs_le (ksmall hm)
  have hk := right_K ht
  have hu : Chart.m*Q' t ≤ -170*Q t := by
    unfold Q'
    nlinarith only [Chart.m_bounds.1,ht.1,(Q_both hm).2]
  unfold slope
  have he : Chart.m*Q' t*K t/Q t ≤ -170*K t := (div_le_iff₀ (Qp hm)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ K t by linarith only [hk])])
  linarith only [hl,he,hk]

theorem speed_range (ht : Good l) : 1 ≤ speed l ∧ speed l ≤ 3 := by
  have he := tau_pos l
  have hm := Chart.m_pos
  have hq : 0 < q := by linarith only [Chart.q_bounds.1]
  have hr : 0 < r l := by linarith only [ht.turn.1]
  have hu : Chart.m*tau l / (q*r l) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos hq hr)).mpr
    have hl := mul_le_mul Chart.q_bounds.1.le ht.turn.1.le (by norm_num) hq.le
    have hv := mul_le_mul Chart.m_bounds.2.le ht.scale.le he.le (by norm_num)
    linarith only [hl,hv]
  unfold speed
  rw [div_div,← mul_div_assoc]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hu]⟩

end Wall

theorem K_decreasing : StrictAntiOn K (Icc (537/1000:ℝ) (541/1000)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (Wall.kd t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [(Wall.kd t).deriv,K']
  nlinarith only [(interior_subset ht).1,WideChord.Wall.a_range.1,WideChord.Wall.b_range.2]

theorem right_df (ht : t ∈ Icc (537/1000:ℝ) (541/1000)) (hk : 0 < K t) :
    deriv Contact.height t ≤ -(1/10) := by
  have hm : t ∈ J := ⟨by linarith only [ht.1],ht.2⟩
  rw [(wall_der (Wall.Qp hm) hk).deriv,div_le_iff₀ (mul_pos Chart.m_pos hk)]
  linarith only [Wall.sr ht,hk,mul_le_mul_of_nonneg_right Chart.m_bounds.2.le hk.le]

theorem Good.sl (ht : Good l) (i : Bool) : 1+100*K (x i l) ≤ |slope (x i l)| := by
  cases i
  · exact (Wall.sl ⟨ht.left.1.le,ht.left.2.le⟩ ht.contacts.apos.2).trans (le_abs_self _)
  · linarith only [Wall.sr ⟨ht.right.1.le,ht.right.2.le⟩,neg_le_abs (slope (x true l))]

theorem Good.h_slope (ht : Good l) : |deriv h l| ≤ 1 := by
  have h := Wall.speed_range ht
  rw [(Wall.h_der' l).deriv,abs_div,abs_neg,abs_of_pos Chart.m_pos,
    abs_of_nonneg (show 0 ≤ Wall.speed l by linarith only [h.1]),div_le_iff₀ Chart.m_pos]
  linarith only [h.2,Chart.m_bounds.1]

theorem Good.h_range (ht : Good l) : 1/4 < h l ∧ h l < 51 := by
  let t := x true l
  have hd : Contact.height t = Chart.T - h l := ht.contacts.right
  have ql : 1/4 ≤ Q t := le_trans (by norm_num) (Q_both (ht.x_mem true)).1
  have kl : 1/4 ≤ K t := le_trans (by norm_num) ht.rightK.1.le
  have hx := Contact.xi_height
  have hu : Contact.Q Contact.xi ≤ 1 := by
    rw [Contact.Q,Chart.Q_formula]
    nlinarith only [sq_nonneg Contact.xi,sq_nonneg (Data.d:ℝ)]
  have hl : 1 ≤ 1/Contact.Q Contact.xi + Contact.a/(Contact.K Contact.xi * Chart.m) :=
    ((le_div_iff₀ Contact.xi_Q).mpr (by simpa using hu)).trans
      (le_add_of_nonneg_right (div_nonneg Contact.a_pos.le (mul_nonneg Contact.xi_K.le Chart.m_pos.le)))
  constructor
  · have hh := Contact.majorant Contact.xi_Q Contact.xi_K Contact.xi_stationary
      ht.contacts.bpos.1 ht.contacts.bpos.2
    rw [hx,ht.contacts.right] at hh
    have ha := mul_le_mul_of_nonneg_left hl (sq_nonneg (x true l - Contact.xi))
    nlinarith only [hh,ha,ht.right.1,ChordForm.xi_range.2]
  · have hk : Contact.K Contact.xi ≤ 1 := Chart.K_upper _ _
    have hn : Chart.T ≤ 0 := hx ▸ add_nonpos (Real.log_nonpos Contact.xi_Q.le hu)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos Contact.xi_K.le hk) Chart.m_pos.le)
    have hb : -(3:ℝ) ≤ Real.log (1/4) := by
      convert Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/4 by norm_num) using 1; norm_num
    have hp : -3 ≤ Real.log (Q t) := hb.trans (Real.log_le_log (by norm_num) ql)
    have hf : -3 ≤ Real.log (K t) := hb.trans (Real.log_le_log (by norm_num) kl)
    have hf' : -1 ≤ Real.log (K t)/Chart.m :=
      (le_div_iff₀ Chart.m_pos).mpr (by linarith only [hf,Chart.m_bounds.1])
    change Real.log (Q t)+Real.log (K t)/Chart.m = Chart.T - h l at hd
    linarith only [hd,hp,hf',hn]

theorem Good.h_bounds (ht : Good l) : 2/1000 < h l ∧ h l < 51 :=
  ⟨(by linarith only [ht.h_range.1]),ht.h_range.2⟩

end
end DeepChord
