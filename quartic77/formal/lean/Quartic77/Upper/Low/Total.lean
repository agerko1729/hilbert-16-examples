import Quartic77.Upper.Low.Mass
import Quartic77.Upper.Low.Tails

/-! # Uniform estimates on the three-term sum across the saddle -/
namespace Lower77.Low
open Low77 (weight epX)
open Peak77.Nominal (upper minor)
noncomputable section
set_option autoImplicit false
variable {F a b l i m o : ℝ}

theorem corrected (hl : Site false F i l) (hr : Site true F m o) :
    |baseline false i/weight F+baseline true m/weight F| ≤ 1001 := by
  have ha := abs_le.mp hl.shift
  have hb := abs_le.mp hr.shift
  have hp := abs_le.mp (pressure hl.band)
  simp only [sub_div,add_div] at ha hb hp
  rw [abs_le]; constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hp.1,hp.2]

theorem total_bound (ht : Turns F a b) (hl : Site false F i l) (hr : Site true F m o) :
    |upper F a b+minor F l i+minor F m o| ≤ 10^11 := by
  have he := abs_le.mp (corrected hl hr)
  have hv := inner_bound hl hr
  have hv' : Ring77.cut m - Ring77.cut i ≤ 500000 := hv.2.trans (by split <;> norm_num)
  have hw := abs_le.mp hl.outerCut
  have hu := abs_le.mp hr.outerCut
  have hy := abs_le.mp (hl.near.upper F)
  have hz := abs_le.mp (hr.near.upper F)
  have hg := abs_le.mp (hl.tail ht)
  have hh := abs_le.mp (hr.tail ht)
  rw [composite ht hl hr,abs_le]
  simp only [part,sg,Bool.false_eq_true,if_false,if_true] at hy hz ⊢
  constructor <;> linarith only [he.1,he.2,hv.1,hv',hw.1,hw.2,hu.1,hu.2,hy.1,hy.2,hz.1,hz.2,
    hg.1,hg.2,hh.1,hh.2,hl.gain.1,hl.gain.2,hr.gain.1,hr.gain.2]

theorem total_neg (ht : Turns F a b) (hl : Site false F i l) (hr : Site true F m o)
    (hb : Real.exp F ≤ 130/10000) :
    upper F a b+minor F l i+minor F m o ≤ -2 := by
  have he := (abs_le.mp (corrected hl hr)).2
  have hv := (inner_bound hl hr).2
  have hp := total_mass hl hr hb
  have hw := (abs_le.mp (outer_diff hl hr hb)).1
  have hy := (abs_le.mp (hl.near.upper F)).2
  have hz := (abs_le.mp (hr.near.upper F)).2
  rw [composite ht hl hr]
  simp only [part,sg,Bool.false_eq_true,if_false,if_true] at hy hz ⊢
  by_cases hn : Real.exp F ≤ 9/1000
  all_goals
    simp only [hn,if_true,if_false] at hv hp
    linarith only [he,hv,hp,hw,hy,hz,hl.noTail ht hb,hr.noTail ht hb]

end
end Lower77.Low
