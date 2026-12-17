import Quartic75.Exterior.ARData

/-! # Location of the four annular contacts and the transverse slope -/
namespace RingChord
open Quartic75 Dyadic
open LowChord (epX ep_left ep_right K_split Q_eq Q' K' slope)
open WideChord.Wall (a_range b_range)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F s : ℝ}

theorem Hit.left (h : Hit b false F s) : s < epX false := by
  have hz : s < 0 := h.side
  have hp : 0 < epX true-s := by linarith only [hz,ep_right.1]
  by_contra! hn
  have hk := h.neg
  rw [K_split] at hk
  exact hk.not_ge (mul_nonneg (mul_nonneg Contact.a_pos.le (sub_nonneg.mpr hn)) hp.le)

theorem Hit.right (h : Hit b true F s) : epX true < s := by
  have hz : 0 < s := h.side
  have hp : 0 < s-epX false := by linarith only [hz,ep_left.2]
  by_contra! hn
  have hk := h.neg
  rw [K_split] at hk
  exact hk.not_ge (mul_nonneg (mul_pos Contact.a_pos hp).le (sub_nonneg.mpr hn))

theorem Hit.inner_dist (h : Hit true j F s) : |s-epX j| ≤ 1/10^30 := by
  have he : -K s < 1/10^30 := h.edge.2
  rw [K_split] at he
  cases j
  · have hx := h.left
    have hp : 1 ≤ Contact.a*(epX true-s) := by
      nlinarith only [ep_left.2,ep_right.1,a_range.1,hx]
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith only [he,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx.le)]
  · have hx := h.right
    have hp : 1 ≤ Contact.a*(s-epX false) := by
      nlinarith only [ep_left.2,ep_right.1,a_range.1,hx]
    rw [abs_of_pos (sub_pos.mpr hx)]
    linarith only [he,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx.le)]

theorem Hit.size (h : Hit b j F s) : |s| < 1 := by
  have he := h.pos
  rw [Q_eq] at he
  rw [abs_lt]
  constructor <;> nlinarith only [he,sq_nonneg (Data.d:ℝ)]

theorem Hit.outer_size (h : Hit false j F s) : 96/100 < |s| := by
  have he : Q s < 6/1000 := h.edge.1
  rw [Q_eq,← sq_abs s] at he
  nlinarith only [he,Chart.d_bounds.1,Chart.d_bounds.2,abs_nonneg s]

theorem Hit.outer_dist (h : Hit false j F s) :
    |s-(if j then LowChord.Fractions.root else -LowChord.Fractions.root)| ≤ Q s := by
  let R := LowChord.Fractions.root
  have hr : 0 < R := LowChord.Fractions.root_pos
  have he : Q s = R^2 - |s|^2 := by
    rw [sq_abs,show R^2 = _ from LowChord.Fractions.root_sq,LowChord.Fractions.Qpoly]
  have hb := h.outer_size
  have hv : |s| < R := by nlinarith only [he,h.pos,hr,hb]
  have hd : R-|s| ≤ Q s := by
    have hk := le_mul_of_one_le_right (sub_nonneg.mpr hv.le)
      (show 1 ≤ R+|s| by linarith only [hv,hb])
    nlinarith only [he,hk]
  cases j
  · have hs : s < 0 := h.side
    rw [abs_of_neg hs] at hv hd
    change |s-(-R)| ≤ _
    rw [abs_of_pos (by linarith only [hv])]
    linarith only [hd]
  · have hs : 0 < s := h.side
    rw [abs_of_pos hs] at hv hd
    change |s-R| ≤ _
    rw [abs_of_neg (sub_neg.mpr hv),neg_sub]
    exact hd

theorem Hit.k_prime (h : Hit b j F s) : 2 ≤ |K' s| ∧ |K' s| ≤ 10 := by
  have hx := abs_lt.mp h.size
  unfold K'
  have ha := mul_lt_mul_of_pos_left hx.1 Contact.a_pos
  have hb := mul_lt_mul_of_pos_left hx.2 Contact.a_pos
  constructor
  · cases j
    · have hu : s < 0 := h.side
      linarith only [mul_neg_of_pos_of_neg Contact.a_pos hu,b_range.1,le_abs_self (2*(Contact.b-Contact.a*s))]
    · have hu : 9/10 ≤ s := by linarith only [ep_right.1,h.right]
      linarith only [mul_le_mul_of_nonneg_left hu Contact.a_pos.le,b_range.2,a_range.1,
        neg_le_abs (2*(Contact.b-Contact.a*s))]
  · rw [abs_le]
    constructor <;> linarith only [ha,hb,a_range.2,b_range.1,b_range.2]

theorem Hit.slope_ne (h : Hit b j F s) : slope s ≠ 0 := by
  have he : |Q' s| = 2*|s| := by rw [Q',abs_mul]; norm_num
  intro hn
  unfold LowChord.slope at hn
  have hu : Chart.m*Q' s*K s = -K' s*Q s :=
    (div_eq_iff h.pos.ne').mp (eq_neg_of_add_eq_zero_left hn)
  have hv := congrArg abs hu
  simp only [abs_mul,abs_neg,abs_of_pos Chart.m_pos,abs_of_pos h.pos,abs_of_neg h.neg,he] at hv
  have hp : 0 ≤ Chart.m*(2*|s|) := mul_nonneg Chart.m_pos.le (by positivity)
  cases b
  · have hl : 1 ≤ 2*|s| := by linarith only [h.outer_size]
    have h₁ := mul_le_mul Chart.m_bounds.1.le hl zero_le_one Chart.m_pos.le
    have h₂ := mul_le_mul h₁ h.edge.2.le (by norm_num) hp
    have h₃ := mul_le_mul h.k_prime.2 h.edge.1.le h.pos.le (by norm_num)
    linarith only [hv,h₂,h₃]
  · have hl : 2*|s| ≤ 2 := by linarith only [h.size]
    have h₁ := mul_le_mul Chart.m_bounds.2.le hl (by positivity) (by norm_num)
    have h₂ := mul_le_mul h₁ h.edge.2.le (neg_pos.mpr h.neg).le (by norm_num)
    have h₃ := mul_le_mul h.k_prime.1 h.edge.1.le (by norm_num) (abs_nonneg _)
    linarith only [hv,h₂,h₃]

#print axioms Hit.slope_ne
end
end RingChord
