import Quartic77.Upper.Exterior.DividedSlope
import Quartic77.Upper.Exterior.Maxima

/-! # The defect of cutting a peak contour along the wall -/
namespace Peak77.Nominal
open Lower77 (pot endflux)
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F l r x y : ℝ}

def minor (F l r : ℝ) := pot l-pot r+∫ z in min (Q l) (Q r)..max (Q l) (Q r), endflux F z

theorem flux_cont (F : ℝ) (hx : 0 < x) : ContinuousAt (endflux F) x :=
  (uD_cont F hx).sub (wD_cont F hx)

theorem flux_int (F : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫ z in x..y, endflux F z) = (∫ z in x..y, uD F z) - ∫ z in x..y, wD F z := by
  have hp {z : ℝ} (hz : z ∈ uIcc x y) : 0 < z := (lt_min hx hy).trans_le hz.1
  have hu : ContinuousOn (uD F) (uIcc x y) :=
    fun _ h => (uD_cont F (hp h)).continuousWithinAt
  have hw : ContinuousOn (wD F) (uIcc x y) :=
    fun _ h => (wD_cont F (hp h)).continuousWithinAt
  exact intervalIntegral.integral_sub hu.intervalIntegrable hw.intervalIntegrable

theorem Contacts.minor_eq (p : Contacts F l r) :
    minor F l r = pot l-pot r + ∫ z in Q l..Q r, endflux F z := by
  have h : Q l ≤ Q r := (Lower77.q_order p.neg p.order).le
  rw [minor,min_eq_left h,max_eq_right h]

theorem Positive.q_order (p : Positive F l r) : Q r < Q l := by
  change Late77.Q r < Late77.Q l
  simp only [Low77.Q_eq]
  nlinarith only [p.pos,p.order]

theorem Positive.minor_eq (p : Positive F l r) :
    minor F l r = pot l-pot r + ∫ z in Q r..Q l, endflux F z := by
  rw [minor,min_eq_right p.q_order.le,max_eq_left p.q_order.le]

end
end Peak77.Nominal

namespace Lower77
open Peak77.Nominal (minor upper prim_diff uD_cont flux_int)
noncomputable section
set_option autoImplicit false
variable {F x y s t : ℝ}

def cap (F : ℝ) := minor F (l F) (r F)

theorem Good.split (ht : Good F) : upper F (a F) (b F) + cap F = -test F := by
  have h₁ := ht.turns.pos
  have h₂ := h₁.trans ht.turns.order
  have hz : 0 < Z F := ht.contacts.left.1
  have hy : 0 < Y F := ht.contacts.right.1
  rw [ht.parts_eq hz,cap,ht.contacts.minor_eq]
  change -2*(∫ z in a F..b F, uD F z) + (pot (l F)-pot (r F)+
    (∫ z in Z F..Y F, endflux F z)) =
    -(pot (r F)-pot (l F) + (∫ z in a F..Z F, uD F z) - (∫ z in b F..Z F, uD F z) +
    (∫ z in a F..Z F, uD F z) - (∫ z in b F..Y F, uD F z) + (∫ z in Z F..Y F, wD F z))
  rw [flux_int F hz hy,prim_diff (uD_cont _) h₁ h₂,prim_diff (uD_cont _) h₁ hz,
    prim_diff (uD_cont _) h₂ hz,prim_diff (uD_cont _) h₂ hy,prim_diff (uD_cont _) hz hy]
  ring

theorem good_of_pair (ht : Turns F x y) (hw : Contacts F s t) : Good F := by
  constructor
  · change Turns F (Peak77.Nominal.turns F).1 (Peak77.Nominal.turns F).2
    rwa [ht.eq]
  · change Contacts F (Peak77.Nominal.contacts F).1 (Peak77.Nominal.contacts F).2
    rwa [hw.eq]

theorem split (ht : Turns F x y) (hw : Contacts F s t) :
    upper F x y + minor F s t = -test F := by
  have he := (good_of_pair ht hw).split
  change upper F (Peak77.Nominal.turns F).1 (Peak77.Nominal.turns F).2 +
    minor F (Peak77.Nominal.contacts F).1 (Peak77.Nominal.contacts F).2 = -test F at he
  rwa [ht.eq,hw.eq] at he

end
end Lower77
