import Quartic75.Exterior.PKAnchorBox

/-! # Recovering the wall contacts without dividing the error by K -/
namespace PKChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C s : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol
local notation "f" => Dyadic.Contact.height

theorem left_box (p : P) (n : Near l v tol C) (hs : s ∈ box l0 (10^4*C)) :
    (-34/100 < s ∧ s < -1223/10000) ∧ s ∈ wallBox ∧
    (-8/10 < K s ∧ K s < 0) ∧ den s < -19/100 := by
  have hb : -34/100 < s ∧ s < -1223/10000 := by
    constructor <;> linarith only [p.left.1,p.left.2,hs.1,hs.2,n.small]
  have ht : s ∈ wallBox := ⟨hb.1.le,by linarith only [hb.2]⟩
  have hu : l0 ∈ wallBox := ⟨by linarith only [p.left.1],by linarith only [p.left.2]⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (K_dist hu ht)
  have hd := (abs_le.mp (den_dist hu ht)).1
  refine ⟨hb,ht,⟨?_,?_⟩,?_⟩ <;>
    linarith only [hl,hr,hd,p.lk.1,p.lk.2,p.dl,box_dist hs,n.small]

theorem right_box (p : P) (n : Near l v tol C) (hs : s ∈ box r0 (10^4*C)) :
    (-1215/10000 < s ∧ s < -116/1000) ∧ s ∈ wallBox ∧
    (-8/10 < K s ∧ K s < 0) ∧ 19/100 < den s := by
  have hb : -1215/10000 < s ∧ s < -116/1000 := by
    constructor <;> linarith only [p.right.1,p.right.2,hs.1,hs.2,n.small]
  have ht : s ∈ wallBox := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hu : r0 ∈ wallBox := ⟨by linarith only [p.right.1],by linarith only [p.right.2]⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (K_dist hu ht)
  have hd := (abs_le.mp (den_dist hu ht)).2
  refine ⟨hb,ht,⟨?_,?_⟩,?_⟩ <;>
    linarith only [hl,hr,hd,p.rk.1,p.rk.2,p.dr,box_dist hs,n.small]

private theorem Q_pos (hs : s ∈ wallBox) : 0 < Q s :=
  lt_of_lt_of_le (by norm_num) (Q_bounds hs).1

private theorem den_bound (hs : s ∈ wallBox) (hk : -8/10 < K s ∧ K s < 0) :
    -600 ≤ Chart.m*Q s*K s ∧ Chart.m*Q s*K s < 0 := by
  have h := mul_pos Chart.m_pos (Q_pos hs)
  have hb := mul_le_of_le_one_right Chart.m_pos.le (Q_bounds hs).2
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hk.1.le h.le,hb,Chart.m_bounds.2],
    mul_neg_of_pos_of_neg h hk.2⟩

theorem contacts_at (p : P) (n : Near l v tol C) :
    Peak75.Nominal.Contacts (F v) (x false v) (x true v) ∧
      x false v ∈ box l0 (10^4*C) ∧ x true v ∈ box r0 (10^4*C) := by
  have hp : 0 ≤ 10^4*C := mul_nonneg (by norm_num) (p.near_pos n).le
  have left (z : ℝ) (hz : z ∈ box l0 (10^4*C)) :
      DifferentiableAt ℝ f z ∧ 3/10000 ≤ deriv f z := by
    obtain ⟨_,h,hk,hd⟩ := p.left_box n hz
    have he := Move.wall_der (Q_pos h) hk.2
    have hb := den_bound h hk
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,le_div_iff_of_neg hb.2]
    linarith only [hb.1,hd]
  have right (z : ℝ) (hz : z ∈ box r0 (10^4*C)) :
      DifferentiableAt ℝ f z ∧ deriv f z ≤ -(3/10000) := by
    obtain ⟨_,h,hk,hd⟩ := p.right_box n hz
    have he := Move.wall_der (Q_pos h) hk.2
    have hb := den_bound h hk
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,div_le_iff_of_neg hb.2]
    linarith only [hb.1,hd]
  have hL : |f l0-F v| ≤ 3/10000*(10^4*C) := by linarith only [p.left_height n]
  have hR : |f r0-F v| ≤ 3/10000*(10^4*C) := by linarith only [p.right_height n]
  obtain ⟨i,hi,he⟩ := bracket hp hL (fun z hz => (left z hz).1) (fun z hz => (left z hz).2)
  obtain ⟨j,hj,hf⟩ := bracket_down hp hR (fun z hz => (right z hz).1) (fun z hz => (right z hz).2)
  obtain ⟨hl,hil,hik,_⟩ := p.left_box n hi
  obtain ⟨hr,hjl,hjk,_⟩ := p.right_box n hj
  have hc : Peak75.Nominal.Contacts (F v) i j :=
    ⟨by linarith only [hl.2,hr.1],by linarith only [hr.2],⟨Q_pos hil,hik.2⟩,
      ⟨Q_pos hjl,hjk.2⟩,he,hf⟩
  have hi' : x false v = i := congrArg Prod.fst hc.eq
  have hj' : x true v = j := congrArg Prod.snd hc.eq
  rw [hi',hj']
  exact ⟨hc,hi,hj⟩

theorem l_close (p : P) : |l0-x false l| ≤ 10^4*tol := box_dist (p.contacts_at p.here).2.1
theorem r_close (p : P) : |r0-x true l| ≤ 10^4*tol := box_dist (p.contacts_at p.here).2.2

end
end PKChord.Anchor
