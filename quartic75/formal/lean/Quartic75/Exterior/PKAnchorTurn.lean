import Quartic75.Exterior.PKAnchorBox

/-! # Recovering the two turns of the negative level -/
namespace PKChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C s : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

theorem low_box (p : P) (n : Near l v tol C) (hs : s ∈ box a0 (10*C)) :
    (82/100 < s ∧ s < 918/1000) ∧ (3/100 < Move.gap s ∧ Move.gap s < 13/10) := by
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak75.Coords.q_pos]; linarith only [Chart.q_bounds.2]
  have hd : |Move.gap s-Move.gap a0| ≤ 13*(10*C) := by
    rw [show Move.gap s-Move.gap a0 = q*(a0-s) by unfold Move.gap; ring]
    exact LateChord.Wall.bm hq (box_dist hs)
  change |Move.gap s - (q*(1-a0)-1)| ≤ _ at hd
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor
  · constructor <;> linarith only [hs.1,hs.2,p.low.1,p.low.2,n.small]
  · constructor <;> linarith only [hl,hu,p.kleft.1,p.kleft.2,n.small]

private theorem low_slope (hs : 0 < s) (hu : s ≤ 1) (hk : 3/100 < Move.gap s) :
    3/10 ≤ deriv Move.base s := by
  have ht : 0 < Move.gap s := by linarith only [hk]
  have hd := mul_pos Chart.m_pos ht
  have hb := mul_le_mul Chart.m_bounds.1.le hk.le (by norm_num) Chart.m_pos.le
  have hq := mul_le_of_le_one_right Peak75.Coords.q_pos.le hu
  have hh := mul_le_of_le_one_right hd.le hu
  rw [(Move.base_der hs ht).deriv,le_div_iff₀ (mul_pos hd hs),Move.det]
  linarith only [hh,hb,hq,Chart.q_bounds.2]

private theorem gap_eq (hk : 0 < Move.gap s) (he : Move.base s = F v) :
    Move.gap s = Peak75.Nominal.kAt (F v) s := by
  rw [Peak75.Nominal.kAt,← he,Move.base,add_sub_cancel_left,
    mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log hk]

theorem turns_at (p : P) (n : Near l v tol C) :
    Peak75.Nominal.Turns (F v) (a v) (b v) ∧ a v ∈ box a0 (10*C) := by
  have hf (t : ℝ) (ht : t ∈ box a0 (10*C)) : DifferentiableAt ℝ Move.base t := by
    obtain ⟨ht,hk⟩ := p.low_box n ht
    exact (Move.base_der (by linarith only [ht.1]) (by linarith only [hk.1])).differentiableAt
  have hd (t : ℝ) (ht : t ∈ box a0 (10*C)) : 3/10 ≤ deriv Move.base t := by
    obtain ⟨ht,hk⟩ := p.low_box n ht
    exact low_slope (by linarith only [ht.1]) (by linarith only [ht.2]) hk.1
  have he : |Move.base a0-F v| ≤ 3/10*(10*C) := by linarith only [p.low_height n]
  obtain ⟨t,ht,ht'⟩ := bracket (by linarith only [p.near_pos n]) he hf hd
  obtain ⟨ha,hk⟩ := p.low_box n ht
  have hb : q*(1-b v)-1 = Peak75.Nominal.kAt (F v) (b v) := by
    rw [qb,Peak75.Nominal.kAt,F,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne']
    rfl
  have hT : Peak75.Nominal.Turns (F v) t (b v) :=
    ⟨by linarith only [ha.1],by linarith only [ha.2,(p.turn_at n).1],
      gap_eq (by linarith only [hk.1]) ht',hb⟩
  have ht₀ : a v = t := congrArg Prod.fst hT.eq
  rw [ht₀]
  exact ⟨hT,ht⟩

theorem a_close (p : P) : |a0-a l| ≤ 10*tol := box_dist (p.turns_at p.here).2

end
end PKChord.Anchor
