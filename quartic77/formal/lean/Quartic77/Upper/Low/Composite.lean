import Quartic77.Upper.Low.Amount
import Quartic77.Upper.Low.Shift

/-! # The sum of the two minors and the whole-peak period -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (B weight)
open Peak77.Nominal (minor upper uD_cont wD_cont flux_int prim_diff)
open Peak77.Whole (A C turns_pair B_inc B_dec)
noncomputable section
set_option autoImplicit false
variable {F a b z i o l m : ℝ} {j : Bool}

theorem past (ht : Turns F a b) (hz : z ∈ Icc b A) : uD F z = 0 := by
  obtain ⟨_,hh,hi,_,he⟩ := turns_pair ht
  have hp := ((ht.pos.trans ht.order).trans_le hz.1)
  have hn : rad true F z ≤ 0 := by
    apply not_lt.mp
    rw [rad_sign hp,←he]
    exact not_lt.mpr (B_dec.antitoneOn ⟨hh.le,hi.le⟩ ⟨hh.le.trans hz.1,hz.2⟩ hz.1)
  rw [uD,show uAbs F z = 0 from Real.sqrt_eq_zero_of_nonpos hn,mul_zero,zero_div]

theorem Site.first (h : Site j F i o) (ht : Turns F a b) : a ≤ Q o := by
  obtain ⟨ha,_,_,he,_⟩ := turns_pair ht
  have hv : 0 < rad true F (Q o) := by
    change 0 < (q*(1-Q o)-1-kAt F (Q o))/delta
    rw [h.out.k]
    have ho := rad_contact true o
    change (q*(1-Q o)-1)/delta = (Low77.X true o)^2+K o/(-delta) at ho
    have hu := ((Low77.Fine.XF true h.far.fit).sq).range 25 200 100 (by cases j <;>decide +kernel)
    push_cast at hu
    rw [sub_neg_eq_add,add_div,ho,div_neg]
    linarith only [hu.1]
  by_contra! hn
  have hh := B_inc ⟨h.out.pos.le,hn.le.trans ha.le⟩ ⟨ht.pos.le,ha.le⟩ hn
  exact not_lt.mpr ((rad_sign h.out.pos).mp hv).le (hh.trans_eq he)

theorem upper_eq (ht : Turns F a b) (hx : 0 < Q i) :
    upperGain F i = -int0 true (Q i)/weight F - ∫ z in Q i..b,uD F z := by
  have hp := ht.pos.trans ht.order
  have hq := zero_pos true
  have he := intervalIntegral.integral_add_adjacent_intervals
    (integrable (fun _ h => uD_cont F h) hx hp)
    (integrable (fun _ h => uD_cont F h) hp hq)
  have hn : (∫ z in b..B true 0, uD F z) = 0 := by
    rw [zeroU,intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun z hz =>
      past ht (by rwa [uIcc_of_le (turns_pair ht).2.2.1.le] at hz)),intervalIntegral.integral_zero]
  rw [hn,add_zero] at he
  unfold upperGain U
  rw [intervalIntegral.integral_sub
    (((mean_c true).div_const _).intervalIntegrable _ _)
    (integrable (fun _ h => uD_cont F h) hx hq),
    intervalIntegral.integral_div,←he,intervalIntegral.integral_symm]
  rfl

theorem lower_eq (hx : 0 < Q i) (hy : 0 < Q o) :
    lowerGain F i o = (∫ z in Q o..Q i,wD F z) - (int0 false (Q i)-int0 false (Q o))/weight F := by
  unfold lowerGain W
  rw [intervalIntegral.integral_sub
    (integrable (fun _ h => wD_cont F h) hy hx)
    (((mean_c false).div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_div,int0_diff]

def tail (F a o : ℝ) := int0 false (Q o)/weight F - ∫ z in a..Q o, uD F z
def part (j : Bool) (F a i o : ℝ) :=
  sg j*(Ring77.cut i-pot o)+baseline j i/weight F + upperGain F i - lowerGain F i o + tail F a o

theorem Site.part_eq (h : Site j F i o) (ht : Turns F a b) :
    part j F a i o = upper F a b/2 + sg j*(pot i-pot o) + ∫ z in Q o..Q i, endflux F z := by
  have hp := ht.pos
  have hq := ht.pos.trans ht.order
  have ho := h.out.pos
  have hi := h.inn.pos
  rw [part,baseline,upper_eq ht hi,lower_eq hi ho,tail,upper,flux_int F ho hi,h.inn.wal,
    prim_diff (uD_cont _) hi hq,prim_diff (uD_cont _) hp ho,
    prim_diff (uD_cont _) hp hq,prim_diff (uD_cont _) ho hi]
  ring

theorem composite (ht : Turns F a b) (hl : Site false F i l) (hr : Site true F m o) :
    upper F a b + minor F l i + minor F m o = part false F a i l + part true F a m o := by
  rw [hl.part_eq ht,hr.part_eq ht,minor,minor,
    min_eq_left hl.order,max_eq_right hl.order,min_eq_right hr.order,max_eq_left hr.order]
  simp only [sg,Bool.false_eq_true,if_false,if_true]
  ring

end
end Lower77.Low
