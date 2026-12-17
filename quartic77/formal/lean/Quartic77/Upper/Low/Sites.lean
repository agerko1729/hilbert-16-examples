import Quartic77.Upper.Low.Contacts

/-! # Ordering the contacts on each side by their Q values -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (epX ep_left ep_right K_split)
open Quartic77.Fixed.Dyadic.Contact (height a_pos)
noncomputable section
set_option autoImplicit false
variable {F x y z i o : ℝ} {j : Bool}

theorem tilt (hs : x ≤ y) (hx : 0 < x) : Q y ≤ Q x := by
  rw [Low77.Q_eq,Low77.Q_eq]
  linarith only [pow_le_pow_left₀ hx.le hs 2]

theorem tilt' (hs : x ≤ y) (hy : y < 0) : Q x ≤ Q y := by
  rcases hs.eq_or_lt with he|he
  · rw [he]
  · exact (q_order hy he).le

theorem wall (h : Hit F x) (k : Hit F y) (hs : side j x) (ht : side j y)
    (hz : z ∈ Icc x y) : 0 < Q z ∧ K z < 0 := by
  rw [K_split]
  cases j
  · change y < 0 at ht
    have ha : y < epX false := neg_mark ht k.neg
    refine ⟨h.pos.trans_le (tilt' hz.1 (hz.2.trans_lt ht)),?_⟩
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a_pos (sub_neg.mpr (hz.2.trans_lt ha)))
      (by linarith only [ep_right.1,ht,hz.2])
  · change 0 < x at hs
    have ha : epX true < x := beyond (j:=true) h.neg hs
    refine ⟨k.pos.trans_le (tilt hz.2 (hs.trans_le hz.1)),?_⟩
    exact mul_neg_of_pos_of_neg (mul_pos a_pos (by linarith only [ep_left.2,hs,hz.1]))
      (by linarith only [ha,hz.1])

theorem stationary (h : Hit F x) (k : Hit F y) (hs : side j x) (ht : side j y) (ho : x < y) :
    ∃ z ∈ Icc x y, PK77.den z = 0 := by
  have hc : ContinuousOn height (Icc x y) := fun u hu =>
    (PK77.Move.wall_der (wall h k hs ht hu).1 (wall h k hs ht hu).2).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero ho hc (h.level.trans k.level.symm)
  have hw := Ioo_subset_Icc_self hz
  obtain ⟨hp,hk⟩ := wall h k hs ht hw
  rw [(PK77.Move.wall_der hp hk).deriv] at he
  refine ⟨z,hw,?_⟩
  simpa only [zero_mul] using (div_eq_iff (mul_ne_zero
    (mul_ne_zero Chart.m_pos.ne' hp.ne') hk.ne)).mp he

theorem separates (h : Hit F x) (k : Hit F y) (hs : side j x) (ht : side j y) (ho : x < y)
    (hf : Domain F) :
    (Q x < 49/1000 ∧ 49/1000 ≤ Q y) ∨ (Q y < 49/1000 ∧ 49/1000 ≤ Q x) := by
  obtain ⟨z,hz,h₀⟩ := stationary h k hs ht ho
  rcases lt_or_ge (Q x) (49/1000) with ha|ha <;>
    rcases lt_or_ge (Q y) (49/1000) with hb|hb
  · have hl := remote_of h hs ha.le
    have hr := remote_of k ht hb.le
    have hp : remote j z := by cases j <;>exact ⟨hl.1.trans hz.1,hz.2.trans hr.2⟩
    exact (hp.den h₀).elim
  · exact .inl ⟨ha,hb⟩
  · exact .inr ⟨hb,ha⟩
  · have hl := abs_le.mp (nearby_of h hf hs ha)
    have hr := abs_le.mp (nearby_of k hf ht hb)
    have hp : nearby j z := abs_le.mpr
      ⟨by linarith only [hz.1,hl.1],by linarith only [hz.2,hr.2]⟩
    exact (hp.den h₀).elim

structure Site (j : Bool) (F i o : ℝ) : Prop where
  band : Domain F
  inn : Hit F i
  out : Hit F o
  left : side j i
  right : side j o
  high : 49/1000 ≤ Q i
  low : Q o < 49/1000

theorem Site.near (h : Site j F i o) : nearby j i := nearby_of h.inn h.band h.left h.high
theorem Site.far (h : Site j F i o) : remote j o := remote_of h.out h.right h.low.le
theorem Site.order (h : Site j F i o) : Q o ≤ Q i := h.low.le.trans h.high

theorem negative (h : Contacts F o i) (hf : Domain F) : Site false F i o := by
  have hi : Hit F i := ⟨h.right.1,h.right.2,h.hi⟩
  have ho : Hit F o := ⟨h.left.1,h.left.2,h.lo⟩
  have ha := h.order.trans h.neg
  rcases separates (j:=false) ho hi ha h.neg h.order hf with hw|hw
  · exact ⟨hf,hi,ho,h.neg,ha,hw.2,hw.1⟩
  · linarith only [tilt' h.order.le h.neg,hw.1,hw.2]

theorem positive (h : Peak77.Nominal.Positive F i o) (hf : Domain F) : Site true F i o := by
  have hi : Hit F i := ⟨h.left.1,h.left.2,h.lo⟩
  have ho : Hit F o := ⟨h.right.1,h.right.2,h.hi⟩
  have ha := h.pos.trans h.order
  rcases separates (j:=true) hi ho h.pos ha h.order hf with hw|hw
  · linarith only [tilt h.order.le h.pos,hw.1,hw.2]
  · exact ⟨hf,hi,ho,h.pos,ha,hw.2,hw.1⟩

end
end Lower77.Low
