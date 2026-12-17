import Quartic75.Combined
import Quartic75.DynamicsGeometry
import Quartic75.ChebFull
import Quartic75.FieldDegree
import Quartic75.FieldEnergy

/-!
# The fixed quartic

The remaining mathematical obligations are collected in `ReturnData`.
In particular, constructing an inhabitant of this type from the numerical
data and the vector field is outside the coverage of this formalization.
-/

namespace Quartic75
open Set
noncomputable section

namespace Chart

def m : ℝ := Data.m
def Q (x y : ℝ) : ℝ := Aux.Q (Aux.U x y) (Aux.W x y)
def K (x y : ℝ) : ℝ := Aux.K (Aux.U x y) (Aux.W x y)
def Kstar (x y : ℝ) : ℝ := Aux.Kstar (Aux.U x y) (Aux.W x y)

def L (w : ℝ × ℝ) : ℝ := 1 / w.2
def X (w : ℝ × ℝ) : ℝ := w.1 / w.2
def Y (w : ℝ × ℝ) : ℝ := L w - Data.d
def ellipse (w : ℝ × ℝ) : ℝ := K (X w) (Y w)
def energy := Aux.energy

def C : ℝ := Real.log (m / Data.q) - (m + 1) * Real.log (1 - 1 / (Data.q : ℝ))
def T : ℝ :=
  sSup {s | ∃ x, 0 < Q x (-Data.d) ∧ 0 < K x (-Data.d) ∧
    s = Real.log (Q x (-Data.d)) + Real.log (K x (-Data.d)) / m}
def marks : Fin 7 → Set ℝ := windows m C T Cheb.ordinary

end Chart

/-- All assumptions for the fixed-field count. The data contain neither fixed
points nor cycles. Segments are required for open intervals of section marks. -/
structure ReturnData where
  /-- The actual return, in either time direction as specified by each band. -/
  P : Fin 7 → ℝ → ℝ
  band : ∀ i, Dynamics.Band field (Chart.marks i) (P i)
  calibration : ∀ i x, x ∈ Chart.marks i → Chart.energy ((band i).line.mark x) = x
  side : ∀ i x hx t, t ∈ Ico 0 ((band i).segment x hx).T →
    Dynamics.quadrant Chart.ellipse Chart.L (((band i).segment x hx).path t) = Dynamics.region i
  cut : ∀ x hx, ∃ t ∈ Ico 0 ((band 1).segment x hx).T,
    |Chart.L (((band 1).segment x hx).path t)| ≤ Cheb.step^2
  full : ∀ x hx t, t ∈ Ico 0 ((band 6).segment x hx).T →
    Cheb.step^2 < |Chart.L (((band 6).segment x hx).path t)|
  ray : ∀ i j, Dynamics.sameRay i j → ∀ y hy t, t ∈ Ioo 0 ((band j).segment y hy).T →
    ((band j).segment y hy).path t ∉ (band i).line.mark '' Chart.marks i
  smooth : ∀ i x, x ∈ Chart.marks i → ContDiffAt ℝ 1 (P i) x
  positive : ∀ (i : Fin 6) x, x ∈ Chart.marks i.castSucc → 0 < deriv (P i.castSucc) x
  /-- The contour integrals in the signed variable h. -/
  I : Fin 6 → ℝ → ℝ
  exterior : Exterior.Estimates Chart.m Chart.C Chart.T Cheb.ordinary Cheb.tolerance
    (displacement Cheb.sigma P) I
  /-- Limiting function for the uncut displacement, polynomial part and tail. -/
  M : ℝ → ℝ
  p : Fin 24 → ℝ
  E : ℂ → ℂ
  differentiable : ∀ z, |z| ≤ 999 / 1000 →
    DifferentiableAt ℝ (P (Fin.last 6)) (Cheb.energy Chart.T Cheb.ordinary z)
  coefficients : ∀ j, |p j - Cheb.coeff j| ≤ 1 / 10 ^ 9
  tail : Cheb.Tail Cheb.ordinary M p E
  perturbation : Cheb.Perturbation Chart.T (P (Fin.last 6)) M

/-- The actual energy label separates the major and annular marks
on the same ray. The numerical separator is obtained from the windows. -/
theorem ReturnData.geometry (h : ReturnData) :
    Dynamics.Geometry h.band Chart.ellipse Chart.L Chart.energy
      (Real.log (1/20)) (Cheb.step^2) := by
  have extmark (i : Fin 6) (x : ℝ) (hx : x ∈ Chart.marks i.castSucc) :
      (i,x) ∈ Exterior.band Chart.m Chart.C Chart.T Cheb.ordinary := by
    simpa only [Chart.marks, windows_castSucc, mem_setOf_eq] using hx
  refine ⟨h.side, h.cut, h.full, ?_, ?_, h.ray⟩
  · intro i hi x hx
    rw [h.calibration i x hx]
    rcases hi with rfl | rfl
    · exact Exterior.major h.exterior (extmark 2 x hx) (Or.inl rfl)
    · exact Exterior.major h.exterior (extmark 3 x hx) (Or.inr rfl)
  · intro i hi x hx
    rw [h.calibration i x hx]
    rcases hi with rfl | rfl
    · exact Exterior.annulus (extmark 4 x hx) (Or.inl rfl)
    · exact Exterior.annulus (extmark 5 x hx) (Or.inr rfl)

/-- Conditional form of Theorem 1. Degree four holds unconditionally. -/
theorem hyperbolic_count_of_return_data (h : ReturnData) :
    (75 : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard := by
  have hu := Cheb.fixed_brackets h.differentiable h.coefficients h.tail h.perturbation
  exact count_from_brackets (ne_of_gt Cheb.sigma_bounds.1) h.band h.geometry.separated
    h.smooth h.positive h.exterior hu

end
end Quartic75
