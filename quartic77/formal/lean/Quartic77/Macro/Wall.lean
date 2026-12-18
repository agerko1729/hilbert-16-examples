import Quartic77.Flow.CCNominalContacts

/-! # Densities for integration along the cutting line -/

namespace Late77
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open ChordForm (wallU wallW)
noncomputable section
abbrev Q := Contact.Q
abbrev K := Contact.K
variable {t : ℝ}

def Q' (t : ℝ) := -2*t
def K' (t : ℝ) := 2*(Contact.b-Contact.a*t)
def T' (t : ℝ) := (Data.t1:ℝ) + 3*(Data.t3:ℝ)*t^2 + 5*(Data.t5:ℝ)*t^4
def omega (t : ℝ) := Aux.omega (wallU t) (wallW t) Data.c Data.e
def B (t : ℝ) := (Chart.m*ChordForm.E (Q t) (wallU t) (wallW t)-Aux.T t)/(Chart.m*Q t)
def num (t : ℝ) :=
  (Chart.m*omega t-T' t)*Q t - (Chart.m-1)*Aux.T t*Q' t - Chart.m^2*Data.g*Q' t*K t
def R (t : ℝ) := num t/(Chart.m*Q t^2*K t)
def slope (t : ℝ) := Chart.m*Q' t*K t/Q t + K' t

namespace Wall
theorem qd (t : ℝ) : HasDerivAt Q (Q' t) t := ChordForm.wall_Q_deriv t

theorem kd (t : ℝ) : HasDerivAt K (K' t) t := by
  apply (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t)).congr_deriv
  unfold K' Aux.dK ChordForm.wallU ChordForm.wallW Aux.U Aux.W Contact.b Contact.a
  ring

end Wall

theorem Q_der (t : ℝ) : HasDerivAt Q (Q' t) t := Wall.qd t
theorem K_der (t : ℝ) : HasDerivAt K (K' t) t := Wall.kd t

theorem wall_der (hq : 0 < Q t) (hk : 0 < K t) :
    HasDerivAt Contact.height (slope t/(Chart.m*K t)) t := by
  apply (((Wall.qd t).log hq.ne').add (((Wall.kd t).log hk.ne').div_const Chart.m)).congr_deriv
  unfold slope
  field_simp [Chart.m_pos.ne']

theorem T_der (t : ℝ) : HasDerivAt Aux.T (T' t) t := by
  have hi := hasDerivAt_id' t
  apply ((((hasDerivAt_const t (Data.t0:ℝ)).add (hi.const_mul (Data.t1:ℝ))).add
    ((hi.pow 3).const_mul (Data.t3:ℝ))).add ((hi.pow 5).const_mul (Data.t5:ℝ))).congr_deriv
  unfold T'
  ring

theorem R_cont (hq : 0 < Q t) (hk : 0 < K t) : ContinuousAt R t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have h0 : Chart.m*Q t^2*K t ≠ 0 := by have := Chart.m_pos; positivity
  unfold R num T' Q' omega Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

theorem omega_eq (t : ℝ) : omega t =
    Aux.A1 (Q t)*Data.e - Aux.A2 (Q t)*Data.c -
    (1/2)*Q t*((Data.a2:ℝ)*Quartic77.Fixed.Dyadic.ChordForm.wallW t-(Data.a5:ℝ)*Quartic77.Fixed.Dyadic.ChordForm.wallU t)
      *Q' t - (Data.g:ℝ)*K' t := by
  have hq := (Q_der t).unique
    (Quartic77.Fixed.Dyadic.ChordForm.Q_deriv (Quartic77.Fixed.Dyadic.ChordForm.wallU_deriv t) (Quartic77.Fixed.Dyadic.ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (Quartic77.Fixed.Dyadic.ChordForm.K_deriv (Quartic77.Fixed.Dyadic.ChordForm.wallU_deriv t) (Quartic77.Fixed.Dyadic.ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl
end
end Late77
