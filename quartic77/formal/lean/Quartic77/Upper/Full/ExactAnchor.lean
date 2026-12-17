import Quartic77.Full.FOAnchor
import Quartic77.Full.FOTabLabel

/-! The rounded pole location is translated to make its contact exact. -/
namespace Full77.Upper
open MidChord.Poly (atZ atZ_ev)
open Level (S Sp atT)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem pole_coeff : |atZ (atT Tab.label.β 0) 0| * 10^560 ≤ S := by decide +kernel

noncomputable section
theorem beta_zero : |Tab.label.real.β 0| ≤ CertReal.tol := by
  have he : |(atZ (atT Tab.label.β 0) 0 : ℝ)| * 10^560 ≤ S := by
    simpa only [Int.cast_mul,Int.cast_abs,Int.cast_pow,Int.cast_ofNat] using
      (Int.cast_le (R:=ℝ)).mpr pole_coeff
  have ha := Level.val_at Tab.label.β 0 (0:ℤ)
  rw [atZ_ev,Int.cast_zero] at ha
  change Tab.label.real.β 0 = _ at ha
  rw [ha,abs_div,abs_of_pos Sp,CertReal.tol,div_le_div_iff₀ Sp (by positivity),one_mul]
  exact he

end
end Full77.Upper
