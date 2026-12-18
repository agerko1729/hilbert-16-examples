import Quartic77.Flow.Base
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Wall differential and reduction to primitives on the central level -/
namespace Quartic77.Fixed.Dyadic
noncomputable section
open Filter Set
open scoped Topology

namespace Contact
def b : ℝ := ((Data.q : ℝ) - Data.p) * Data.c * Data.e * Data.d
def R (x : ℝ) : ℝ := Q x * (b - a*x) - Chart.m*x*K x
def height (x : ℝ) : ℝ := Real.log (Q x) + Real.log (K x) / Chart.m

theorem a_pos : 0 < a := by
  have hc : 0 < (Data.c:ℝ) := by linarith only [Chart.rotation_bounds.1]
  have hp : 0 < (Data.p:ℝ) := by linarith only [Chart.p_bounds.1]
  have hq : 0 < (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  unfold a
  positivity

theorem contact_eq : height xi = Chart.T := rfl
end Contact

namespace ChordForm
variable {U W : ℝ → ℝ} {t i j : ℝ}

def E (z u w : ℝ) := Aux.A1 z * w - Aux.A2 z * u

def primitive (u w : ℝ) := E (Aux.Q u w) u w / (Aux.Q u w * Aux.K u w)

def H (a b c z : ℝ) :=
  (Chart.m-1)*a + Chart.m*b*z + (Chart.m+3/2)*c*z^2

def H₁ (z : ℝ) := H Data.a0 Data.a1 Data.a2 z
def H₂ (z : ℝ) := H Data.a3 Data.a4 Data.a5 z

def F (x u w : ℝ) :=
  (Chart.m * (E (Aux.Q u w) u w - Data.g * Aux.K u w) - Aux.T x) /
    (Aux.Q u w * Aux.K u w)

def dzCoeff (z k u w : ℝ) :=
  (Data.g : ℝ)*Chart.m/z^2 - (H₁ z*w-H₂ z*u)/(z^2*k)

private theorem quadratic_deriv {Z : ℝ → ℝ} {z' : ℝ} (hz : HasDerivAt Z z' t)
    (a b c : ℝ) :
    HasDerivAt (fun s => a + b*Z s + c*(Z s)^2) ((b+2*c*Z t)*z') t := by
  apply (((hasDerivAt_const t a).add (hz.const_mul b)).add
    ((hz.pow 2).const_mul c)).congr_deriv
  simp
  ring

/-- The difference between the original and reduced differentials is
the actual derivative of E/(QK) on either path. The wall correction
vanishes whenever the path has constant height. -/
theorem primitive_deriv (x : ℝ) (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : Aux.Q (U t) (W t) ≠ 0) (hk : Aux.K (U t) (W t) ≠ 0) :
    HasDerivAt (fun s => primitive (U s) (W s))
      (psi x (U t) (W t) i j -
        (F x (U t) (W t) * df (U t) (W t) i j +
         dzCoeff (Aux.Q (U t) (W t)) (Aux.K (U t) (W t)) (U t) (W t) *
           Aux.dQ (U t) (W t) i j)) t := by
  have hz' := Q_deriv hu hw
  have hk' := K_deriv hu hw
  have ha := quadratic_deriv hz' Data.a0 Data.a1 Data.a2
  have hb := quadratic_deriv hz' Data.a3 Data.a4 Data.a5
  apply (((ha.mul hw).sub (hb.mul hu)).div (hz'.mul hk') (mul_ne_zero hz hk)).congr_deriv
  dsimp only [psi, F, E, df, dzCoeff, H₁, H₂, H, Aux.omega, Aux.A1, Aux.A2,
    Pi.mul_apply, Pi.sub_apply]
  generalize Aux.Q (U t) (W t) = z at hz ⊢
  generalize Aux.K (U t) (W t) = k at hk ⊢
  have hm := Chart.m_pos.ne'
  field_simp
  ring

def wallU (x : ℝ) := Aux.U x (-Data.d)
def wallW (x : ℝ) := Aux.W x (-Data.d)
def wallF (x : ℝ) := F x (wallU x) (wallW x)
def wallPsi (x : ℝ) := psi x (wallU x) (wallW x) Data.c Data.e
def arcPsi (U W : ℝ → ℝ) (x : ℝ) :=
  Aux.omega (U x) (W x) (deriv U x) (deriv W x) /
    (Aux.Q (U x) (W x) * Aux.K (U x) (W x))

theorem wallU_deriv (x : ℝ) : HasDerivAt wallU (Data.c : ℝ) x := by
  unfold wallU Aux.U
  simpa using ((hasDerivAt_id x).const_mul (Data.c:ℝ)).sub_const ((Data.e:ℝ) * (-Data.d))

theorem wallW_deriv (x : ℝ) : HasDerivAt wallW (Data.e : ℝ) x := by
  unfold wallW Aux.W
  simpa using ((hasDerivAt_id x).const_mul (Data.e:ℝ)).add_const ((Data.c:ℝ) * (-Data.d))

theorem wall_height_deriv {x : ℝ} (hz : Contact.Q x ≠ 0) (hk : Contact.K x ≠ 0) :
    HasDerivAt Contact.height (df (wallU x) (wallW x) Data.c Data.e) x :=
  height_deriv (wallU_deriv x) (wallW_deriv x) hz hk

theorem wall_Q_deriv (x : ℝ) : HasDerivAt Contact.Q (-2*x) x := by
  apply (Q_deriv (wallU_deriv x) (wallW_deriv x)).congr_deriv
  unfold Aux.dQ wallU wallW Aux.U Aux.W
  linear_combination -2*x * Chart.unit_rotation

theorem wall_deriv {x : ℝ} (hz : Contact.Q x ≠ 0) (hk : Contact.K x ≠ 0) :
    HasDerivAt (fun s => primitive (wallU s) (wallW s))
      (wallPsi x - (wallF x * deriv Contact.height x +
        dzCoeff (Contact.Q x) (Contact.K x) (wallU x) (wallW x) * (-2*x))) x := by
  have h := primitive_deriv x (wallU_deriv x) (wallW_deriv x) hz hk
  have hq := (Q_deriv (wallU_deriv x) (wallW_deriv x)).unique (wall_Q_deriv x)
  rw [hq, ← (wall_height_deriv hz hk).deriv] at h
  exact h

/-- No wall correction is needed on the level arc. -/
theorem arc_deriv {x h : ℝ} (hu : DifferentiableAt ℝ U x) (hw : DifferentiableAt ℝ W x)
    (hz : Aux.Q (U x) (W x) ≠ 0) (hk : Aux.K (U x) (W x) ≠ 0)
    (hf : (fun s => height (U s) (W s)) =ᶠ[𝓝 x] fun _ => h) :
    HasDerivAt (fun s => primitive (U s) (W s))
      (arcPsi U W x - dzCoeff (Aux.Q (U x) (W x)) (Aux.K (U x) (W x)) (U x) (W x) *
        Aux.dQ (U x) (W x) (deriv U x) (deriv W x)) x := by
  have hd := (height_deriv hu.hasDerivAt hw.hasDerivAt hz hk).unique
    ((hasDerivAt_const x h).congr_of_eventuallyEq hf)
  have hp := primitive_deriv x hu.hasDerivAt hw.hasDerivAt hz hk
  simpa only [psi, arcPsi, hd, mul_zero, sub_zero, zero_add] using hp

/-! ## The fixed-sign radicals -/

def delta : ℝ := (Data.q : ℝ) - Data.p

theorem delta_pos : 0 < delta := by
  unfold delta
  linarith only [Chart.q_bounds.1, Chart.p_bounds.2]

end ChordForm
end
end Quartic77.Fixed.Dyadic
