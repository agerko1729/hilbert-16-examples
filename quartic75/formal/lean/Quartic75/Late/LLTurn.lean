import Quartic75.Late.LLData
import Quartic75.Medium.MCResidual

/-! # Exact probes for the value of Q at the turn -/
namespace LateChord.Cert
open Quartic75 MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one one_fit)
open MidChord.Input (q q_fits)
set_option autoImplicit false

def tauM (r0 : ℤ) : Model := one - q * (one - literal r0)

noncomputable section
def tauR (r0 : ℤ) := 1-(Data.q:ℝ)*(1-val r0)
def ell (r0 : ℤ) := Real.log (tauR r0)
variable {r0 : ℤ}

theorem tau_ell (ht : 0 < tauR r0) : tau (ell r0) = tauR r0 :=
  Real.exp_log ht

theorem r_ell (ht : 0 < tauR r0) : r (ell r0) = val r0 := by
  rw [r, tau_ell ht, tauR, div_eq_iff (by linarith only [Chart.q_bounds.1])]
  ring

theorem tauM_fit {t : ℝ} (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (tauM r0) (tau (ell r0)) := by
  rw [tau_ell hp]
  exact one_fit.sub (q_fits.mul (one_fit.sub (literal_fits _)) ht)

theorem r_fit {t : ℝ} (hp : 0 < tauR r0) :
    Fits t (literal r0) (r (ell r0)) := by
  rw [r_ell hp]
  exact literal_fits _

end
end LateChord.Cert
