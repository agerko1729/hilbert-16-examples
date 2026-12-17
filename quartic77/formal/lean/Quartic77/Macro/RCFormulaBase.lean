import Quartic77.Macro.Wall

/-!
# The reference value on the ellipse K = 0

At a cut endpoint both ellipse coordinates give the same Q. The
normalized chord endpoints and moments below match the inputs to
the one-variable quadrature on each of the two coordinate axes.
-/
namespace EllipseRef77
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW delta)
noncomputable section
set_option autoImplicit false

def A : ℝ := 1 - 1/(Data.q:ℝ)
def L : ℝ := 1 - 1/(Data.p:ℝ)
def epX (i : Bool) : ℝ :=
  if i then Quartic77.Concrete.xp else Quartic77.Input.xm
def rho (i : Bool) := Quartic77.Fixed.Dyadic.Contact.Q (epX i) / A

def moment (C R : ℝ) := ∫ t in (0:ℝ)..1, (C+(R-C)*t^2)^(Chart.m-1:ℝ)
def moment2 (C R : ℝ) :=
  (R*R^(Chart.m-1:ℝ) + 2*Chart.m*C*moment C R) / (2*Chart.m+1)

def ep (i : Bool) :=
  let x := epX i
  let R := rho i
  wallU x * (Data.a3 * moment 1 R + A * (Data.a4 + Data.a5*A) * moment2 1 R) -
    wallW x * (Data.a0 * moment (L/A) R + A * (Data.a1 + Data.a2*L) * moment2 (L/A) R) +
    R^(Chart.m-1:ℝ) * Aux.T x / Chart.m

def reference := ep true - ep false

def zu (u : ℝ) := A - delta*u^2/(Data.q:ℝ)
def zw (w : ℝ) := L + delta*w^2/(Data.p:ℝ)
def eu (x : ℝ) := (Quartic77.Fixed.Dyadic.Contact.Q x/A)^Chart.m * Late77.B x

theorem A_pos : 0 < A := by
  unfold A
  rw [sub_pos, div_lt_one (by linarith only [Chart.q_bounds.1])]
  linarith only [Chart.q_bounds.1]

theorem L_pos : 0 < L := by
  unfold L
  rw [sub_pos, div_lt_one (by linarith only [Chart.p_bounds.1])]
  linarith only [Chart.p_bounds.1]

theorem epX_K (i : Bool) : Quartic77.Fixed.Dyadic.Contact.K (epX i) = 0 := by
  cases i
  · change Quartic77.Fixed.Dyadic.Contact.K Quartic77.Input.xm = 0
    rw [← Quartic77.Fixed.Dyadic.Contact.wallK, Quartic77.Concrete.K_xm, Rat.cast_zero]
  · change Quartic77.Fixed.Dyadic.Contact.K Quartic77.Concrete.xp = 0
    rw [← Quartic77.Fixed.Dyadic.Contact.wallK, Quartic77.Concrete.K_xp, Rat.cast_zero]

theorem ellipse_Q {u w : ℝ} (hk : Aux.K u w = 0) :
    Aux.Q u w = zu u ∧ Aux.Q u w = zw w := by
  have hp : (Data.p:ℝ) ≠ 0 := ne_of_gt (by linarith only [Chart.p_bounds.1])
  have hq : (Data.q:ℝ) ≠ 0 := ne_of_gt (by linarith only [Chart.q_bounds.1])
  unfold Aux.K at hk
  unfold Aux.Q zu zw A L delta
  constructor <;> field_simp <;> linarith only [hk]

theorem zw_pos (w : ℝ) : 0 < zw w := by
  have hp : 0 < (Data.p:ℝ) := by linarith only [Chart.p_bounds.1]
  have hd := Quartic77.Fixed.Dyadic.ChordForm.delta_pos
  have hl := L_pos
  unfold zw
  positivity

theorem epX_Q (i : Bool) :
    Quartic77.Fixed.Dyadic.Contact.Q (epX i) = zu (wallU (epX i)) ∧
    Quartic77.Fixed.Dyadic.Contact.Q (epX i) = zw (wallW (epX i)) :=
  ellipse_Q (epX_K i)

theorem epX_Q_pos (i : Bool) : 0 < Quartic77.Fixed.Dyadic.Contact.Q (epX i) := by
  rw [(epX_Q i).2]
  exact zw_pos _

theorem rho_pos (i : Bool) : 0 < rho i := div_pos (epX_Q_pos i) A_pos


end
end EllipseRef77
