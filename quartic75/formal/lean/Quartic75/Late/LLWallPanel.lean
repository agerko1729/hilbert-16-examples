import Quartic75.Late.LLPanelBase
import Quartic75.Late.LLWallEq

/-! # Polynomial residual on the wall -/
namespace LateChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

def wr (z c w : ℝ) :=
  w*(Chart.m*Q z^2*K z) - num z + c*Chart.m*(K' z*Q z^2+Chart.m*Q' z*Q z*K z)

structure WallPanel (tol a b c : ℝ) (pw : ℝ → ℝ) : Prop where
  magnitude : |c| ≤ 10
  cont : Continuous pw
  res : ∀ t ∈ Icc (-1:ℝ) 1, |wr (X a b t) c (pw t)| ≤ tol

theorem wr_eq {t : ℝ} (hq : 0 < Q t) (hk : 0 < K t) (c w : ℝ) :
    wr t c w = (w-corrected c t)*(Chart.m*Q t^2*K t) := by
  unfold wr corrected R
  field_simp [Chart.m_pos.ne']
  ring

theorem omega_eq (t : ℝ) : omega t =
    Aux.A1 (Q t)*Data.e - Aux.A2 (Q t)*Data.c -
    (1/2)*Q t*((Data.a2:ℝ)*Dyadic.ChordForm.wallW t-(Data.a5:ℝ)*Dyadic.ChordForm.wallU t)
      *Q' t - (Data.g:ℝ)*K' t := by
  have hq := (Q_der t).unique
    (Dyadic.ChordForm.Q_deriv (Dyadic.ChordForm.wallU_deriv t) (Dyadic.ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (Dyadic.ChordForm.K_deriv (Dyadic.ChordForm.wallU_deriv t) (Dyadic.ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

end
end LateChord
