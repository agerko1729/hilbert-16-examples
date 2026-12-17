import Quartic75.Exterior.PKData
import Quartic75.Medium.MCResidual

/-! # Exact probes for the value of Q at the turn -/
namespace PKChord.Cert
open Quartic75 MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one one_fit)
open MidChord.Input (q_fits)
set_option autoImplicit false

def tauM (b0 : ℤ) : Model := MidChord.Input.q * (one - literal b0) - one

noncomputable section
def tauR (b0 : ℤ) := q*(1-val b0)-1
def ell (b0 : ℤ) := Real.log (tauR b0)
variable {b0 : ℤ}

theorem tau_ell (ht : 0 < tauR b0) : tau (ell b0) = tauR b0 :=
  Real.exp_log ht

theorem b_ell (ht : 0 < tauR b0) : b (ell b0) = val b0 := by
  rw [b, tau_ell ht, tauR, div_eq_iff (by linarith only [Chart.q_bounds.1])]
  ring

theorem tauM_fit {t : ℝ} (hp : 0 < tauR b0) (ht : |t| ≤ 1) :
    Fits t (tauM b0) (tau (ell b0)) := by
  rw [tau_ell hp]
  exact (q_fits.mul (one_fit.sub (literal_fits _)) ht).sub one_fit

theorem b_fit {t : ℝ} (hp : 0 < tauR b0) :
    Fits t (literal b0) (b (ell b0)) := by
  rw [b_ell hp]
  exact literal_fits _

end
end PKChord.Cert

