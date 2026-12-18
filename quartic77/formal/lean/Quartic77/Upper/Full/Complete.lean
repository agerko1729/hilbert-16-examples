import Quartic77.Upper.Full.Band1Done
import Quartic77.Upper.Full.Band2Done
import Quartic77.Upper.Full.Band3Done
import Quartic77.Upper.Full.Band4Done
import Quartic77.Upper.Full.Band5Done
import Quartic77.Upper.Full.Band6Done

/-! Complete exclusion of additional cycles reaching the full-oval energy range. -/
namespace Whole77

namespace Broad
theorem checks (h : ℝ) (hh : h∈strip) (hl : 1/10^22<h) : Verified h := by
  have hr := hl.le.trans (range hh).1
  have hu := (range hh).2.2.1
  by_cases a : 32*r h≤1
  · exact Band1.joined.checkedFirst Band1.margin_ok hh hr a
  by_cases b : 16*r h≤1
  · exact Band2.joined.checked Band2.margin_ok hh hr (by norm_num; linarith only [a]) (by norm_num; linarith only [b])
  by_cases c : 8*r h≤1
  · exact Band3.joined.checked Band3.margin_ok hh hr (by norm_num; linarith only [b]) (by norm_num; linarith only [c])
  by_cases d : 4*r h≤1
  · exact Band4.joined.checked Band4.margin_ok hh hr (by norm_num; linarith only [c]) (by norm_num; linarith only [d])
  by_cases e : 2*r h≤1
  · exact Band5.joined.checked Band5.margin_ok hh hr (by norm_num; linarith only [d]) (by norm_num; linarith only [e])
  exact Band6.joined.checked Band6.margin_ok hh hr (by norm_num; linarith only [e]) (by norm_num; linarith only [hu])
end Broad

open Quartic75.Dynamics Quartic77.Fixed
variable {Γ : Set Plane} {l : Quartic77.Upper.ChartLoop Γ} {j : ℝ}

/-- Every periodic orbit reaching the high-energy central region belongs to the
twenty-element set of full returns. -/
theorem High.complete (H : High l j) : Γ ∈ Full77.Upper.found :=
  H.complete_of_checks Broad.checks

theorem energy_upper (hp : PeriodicOrbit Quartic77.Concrete.system Γ)
    (hK : 0 < Chart.K (l.x j) (l.y j))
    (hh : Chart.T+2*Quartic77.Upper.Clear.dec 4000 ≤ Quartic77.Upper.Clear.energy (l.x j) (l.y j)) :
    Γ ∈ Full77.Upper.found := (high_of_energy hp hK hh).complete

end Whole77
