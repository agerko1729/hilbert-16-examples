import Quartic75.Full.FOSamples
import Quartic75.Full.FOModelResidual
import Quartic75.Full.FOSizeBox

/-! # From integer residuals to estimates on the entire level interval -/
namespace Full75.Table
set_option autoImplicit false

theorem Samples.valid {P : Box} {T : Label}
    (h : Samples P T) (hp : P.Sized) (hk : Level.LabelBound T.real) :
    P.real.Valid T.real := by
  apply hp.valid
  · intro j hj w hw
    apply (hp.bound hj).turn.verify le_rfl _ (Level.wide_abs (CertReal.dom_wide hw))
    intro n hn
    simpa only [Int.cast_natCast] using
      P.turn_node (n:ℤ) (abs_le.mpr hj) (h n hn).1
  · intro j hj w hw
    apply (hp.bound hj).gauge.verify le_rfl _ (Level.wide_abs (CertReal.dom_wide hw))
    intro n hn
    simpa only [Int.cast_natCast] using
      P.gauge_node (n:ℤ) (abs_le.mpr hj) (h n hn).2.1
  · intro j hj w hw
    apply ((hp.bound hj).score hk).verify le_rfl _ (Level.wide_abs (CertReal.dom_wide hw))
    intro n hn
    simpa only [Int.cast_natCast] using
      P.score_node T (n:ℤ) (abs_le.mpr hj) (h n hn).2.2
end Full75.Table
