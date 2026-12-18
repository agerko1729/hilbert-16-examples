import Quartic77.Full.FOModelInputs
import Quartic77.Full.FOCoeffFits
import Quartic77.Full.FOField
import Quartic77.Full.FORealPanel

/-!
# From integer residual checks to real sample-level error bounds

The turn, gauge and score bounds are simultaneous in the local
arc coordinate. The anchor is checked at the center of a panel.
-/
namespace Full77.Table.Box
open Packed
open Packed.Model (Fits)
set_option autoImplicit false
variable (P : Box) {s : ℝ}

theorem turn_fits (k : ℤ) (hs : |s| ≤ 1) :
    Fits s (P.turn k) (P.real.turn s k) :=
  (field_fits s).turn hs (P.t_fits hs) P.i_fits (fastNode_fits P.L k s) (dx_fits P.L k)

theorem anchor_fits (k : ℤ) : Fits 0 (P.anchor k) (P.real.anchor 0 k) :=
  (field_fits 0).anchor (by norm_num) P.center_fits (atZero_fits P.L k) (atZero_dy P.L k)

theorem gauge_fits (k : ℤ) (hs : |s| ≤ 1) :
    Fits s (P.gauge k) (P.real.gauge s k) :=
  (field_fits s).gauge hs (P.t_fits hs) P.i_fits (fastNode_fits P.L k s) (dx_fits P.A k)

theorem score_fits (T : Label) (k : ℤ) (hs : |s| ≤ 1) :
    Fits s (P.score T k) (P.real.score T.real s k) :=
  (field_fits s).score hs (P.t_fits hs) P.i_fits (fastNode_fits P.L k s) (dx_fits P.L k)
    (fastNode_fits P.A k s) (dx_fits P.A k) (atZero_fits T.b k) (Fits.const k)
    (atZero_fits T.V k) (atZero_fits T.ρ k) (atZero_fits T.β k) (dx_fits P.F k)

theorem turn_node (k : ℤ) (hs : |s| ≤ 1) (hc : (P.turn k).check) :
    |P.real.turn s k| ≤ 1/10^610 :=
  (P.turn_fits k hs).check hs hc

theorem anchor_node (k : ℤ) (hc : (P.anchor k).check) :
    |P.real.anchor 0 k| ≤ 1/10^610 :=
  (P.anchor_fits k).check (by norm_num) hc

theorem gauge_node (k : ℤ) (hs : |s| ≤ 1) (hc : (P.gauge k).check) :
    |P.real.gauge s k| ≤ 1/10^610 :=
  (P.gauge_fits k hs).check hs hc

theorem score_node (T : Label) (k : ℤ) (hs : |s| ≤ 1) (hc : (P.score T k).check) :
    |P.real.score T.real s k| ≤ 1/10^610 :=
  (P.score_fits T k hs).check hs hc

end Full77.Table.Box
