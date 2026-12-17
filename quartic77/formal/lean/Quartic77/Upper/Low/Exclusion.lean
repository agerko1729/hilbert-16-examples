import Quartic77.Upper.Low.Total
import Quartic77.Upper.Low.Compare

/-! # Nonvanishing of the exterior combinations on the saddle band -/
namespace Lower77.Low
open Peak77.Nominal (upper minor Positive)
noncomputable section
set_option autoImplicit false
variable {F a b l i j r : ℝ}

structure Margins (N L R : ℝ) : Prop where
  whole : 1 < |N|
  left : 1 < |L|
  right : 1 < |R|
  whole_left : 1 < |N+L|
  whole_right : 1 < |N+R|
  both : 1 < |L+R|

theorem margins (turn : Turns F a b) (left : Contacts F l i) (right : Positive F j r)
    (hl : -5541/1000 ≤ F) (hr : Real.exp F ≤ 4818/100000) :
    Margins (upper F a b) (minor F l i) (minor F j r) := by
  have ha := negative left ⟨hl,hr⟩
  have hb := positive right ⟨hl,hr⟩
  have hv := hb.right_neg
  have hu := hb.compare turn
  have hp := (abs_le.mp (total_bound turn ha hb)).1
  constructor
  · exact lt_of_lt_of_le (by linarith only [hu,hv]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith only [hu,hv,hp]) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith only [hv]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith only [hv,hp]) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith only [hu,hv]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith only [hu,hv,hp]) (le_abs_self _)

theorem all_three (turn : Turns F a b) (left : Contacts F l i) (right : Positive F j r)
    (hl : -5541/1000 ≤ F) (hr : Real.exp F ≤ 130/10000) :
    1 < |upper F a b + minor F l i + minor F j r| := by
  have hf : Domain F := ⟨hl,by linarith only [hr]⟩
  have hp := total_neg turn (negative left hf) (positive right hf) hr
  exact lt_of_lt_of_le (by linarith only [hp]) (neg_le_abs _)

end
end Lower77.Low
