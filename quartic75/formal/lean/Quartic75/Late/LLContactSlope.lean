import Quartic75.Late.LLContactBase

/-! # Wall slopes with the small conic denominator removed -/
namespace LateChord
noncomputable section
open Quartic75 Dyadic Set
set_option autoImplicit false
variable {t l : ℝ}
local notation "J" => Icc (-117/1000:ℝ) (321/1000)
local notation "q" => (Data.q:ℝ)

def slope (t : ℝ) := Chart.m*Q' t*K t/Q t + K' t

namespace Wall
theorem qd (t : ℝ) : HasDerivAt Q (Q' t) t := ChordForm.wall_Q_deriv t

theorem kd (t : ℝ) : HasDerivAt K (K' t) t := by
  apply (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t)).congr_deriv
  unfold K' Aux.dK ChordForm.wallU ChordForm.wallW Aux.U Aux.W Contact.b Contact.a
  ring

theorem qsmall (ht : t ∈ J) : |Q' t| ≤ 1 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem ksmall (ht : t ∈ J) : |K' t| ≤ 5 := by
  unfold K'
  have hl := mul_le_mul_of_nonneg_left ht.1 Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left ht.2 Contact.a_pos.le
  exact abs_le.mpr ⟨by linarith only [hu,MidChord.Wall.a_bound,MidChord.Wall.b_bound.1],
    by linarith only [hl,MidChord.Wall.a_bound,MidChord.Wall.b_bound.2]⟩

theorem Qp (ht : t ∈ J) : 0 < Q t := lt_of_lt_of_le (by norm_num) (Q_both ht).1

theorem sl (ht : t ∈ Icc (-117/1000:ℝ) (-105/1000)) (hk : 0 < K t) :
    1 + 100*K t ≤ slope t := by
  have hm : t ∈ J := ⟨ht.1,by linarith only [ht.2]⟩
  have hl : 1 ≤ K' t := by
    unfold K'
    have hp := mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le (show t ≤ 0 by linarith only [ht.2])
    linarith only [hp,MidChord.Wall.b_bound.1]
  have hu : 100*Q t ≤ Chart.m*Q' t := by
    unfold Q'
    nlinarith only [Chart.m_bounds.1,ht.2,(Q_both hm).2]
  unfold slope
  have he : 100*K t ≤ Chart.m*Q' t*K t/Q t := (le_div_iff₀ (Qp hm)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hu hk.le])
  linarith only [hl,he]

theorem sr (ht : t ∈ Icc (12/100:ℝ) (321/1000)) :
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

def speed (l : ℝ) := 1+Chart.m*(tau l / q / r l)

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

theorem h_der' (l : ℝ) : HasDerivAt h (-speed l / Chart.m) l := by
  apply (h_der l).congr_deriv
  unfold speed
  field_simp [Chart.m_pos.ne']
  ring

end Wall

theorem wall_der (hq : 0 < Q t) (hk : 0 < K t) :
    HasDerivAt Contact.height (slope t/(Chart.m*K t)) t := by
  apply (((Wall.qd t).log hq.ne').add (((Wall.kd t).log hk.ne').div_const Chart.m)).congr_deriv
  unfold slope
  field_simp [Chart.m_pos.ne']

theorem left_df (ht : t ∈ Icc (-117/1000:ℝ) (-105/1000)) (hk : 0 < K t) :
    1/10 ≤ deriv Contact.height t := by
  have hm : t ∈ J := ⟨ht.1,by linarith only [ht.2]⟩
  rw [(wall_der (Wall.Qp hm) hk).deriv,le_div_iff₀ (mul_pos Chart.m_pos hk)]
  linarith only [Wall.sl ht hk,hk,mul_le_mul_of_nonneg_right Chart.m_bounds.2.le hk.le]

theorem right_df (ht : t ∈ Icc (12/100:ℝ) (321/1000)) (hk : 0 < K t) :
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

theorem Good.h_range (ht : Good l) : 1/100 < h l ∧ h l < 51 := by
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
end LateChord
