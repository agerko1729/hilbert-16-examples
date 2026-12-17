import Quartic75.ExteriorAssemble
import Quartic75.Mixed

/-!
# A reduction to path estimates, analytic charts, and numerical enclosures

This variant proves the C¹ return comparisons from estimates on
paths and local analytic functions. The analytic and numerical data
in the structure still have to be supplied.
-/

namespace Quartic75
noncomputable section
open Set

structure AnalyticData where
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
  I : Fin 6 → ℝ → ℝ
  exterior : VerifiedExterior P I
  M : ℝ → ℝ
  p : Fin 24 → ℝ
  E : ℂ → ℂ
  coefficients : ∀ j, |p j - Cheb.coeff j| ≤ 1 / 10 ^ 9
  tail : Cheb.Tail Cheb.ordinary M p E
  mixed : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10),
    ∃ A, Cheb.Mixed Chart.T s (P (Fin.last 6)) M A

private theorem full_range {x : ℝ} (hx : x ∈ Chart.marks (Fin.last 6)) :
    x - Chart.T ∈ Ioo (1/10^50) (1/10^10) := by
  rw [Chart.marks, windows_last] at hx
  obtain ⟨k,hl,hr⟩ := hx
  have h₁ := Cheb.energy_offset (c := Chart.T) Cheb.ordinary_bounds.1 Cheb.ordinary_bounds.2
    (Cheb.in_domain (left_mem_Icc.mpr (Cheb.window k).2.1.le))
  have h₂ := Cheb.energy_offset (c := Chart.T) Cheb.ordinary_bounds.1 Cheb.ordinary_bounds.2
    (Cheb.in_domain (right_mem_Icc.mpr (Cheb.window k).2.1.le))
  exact ⟨h₁.1.trans (sub_lt_sub_right hl _), (sub_lt_sub_right hr _).trans h₂.2⟩

theorem AnalyticData.full_regular (h : AnalyticData) (x : ℝ)
    (hx : x - Chart.T ∈ Ioo (1/10^50) (1/10^10)) :
    ContDiffAt ℝ 1 (h.P (Fin.last 6)) x := by
  obtain ⟨_,hc⟩ := h.mixed (x-Chart.T) hx
  have hd := hc.regular
  rwa [show Chart.T + (x - Chart.T) = x by ring] at hd

/-- Use the variational estimate on all exterior intervals, then
the holomorphic estimate on the full-oval intervals. -/
def AnalyticData.toReturnData (h : AnalyticData) : ReturnData where
  P := h.P
  band := h.band
  calibration := h.calibration
  side := h.side
  cut := h.cut
  full := h.full
  ray := h.ray
  smooth := Fin.lastCases (fun x hx ↦ h.full_regular x (full_range hx)) h.exterior.smooth
  positive := h.exterior.positive
  I := h.I
  exterior := h.exterior.toEstimates
  M := h.M
  p := h.p
  E := h.E
  differentiable := by
    intro z hz
    exact (h.full_regular _
      (Cheb.energy_offset Cheb.ordinary_bounds.1 Cheb.ordinary_bounds.2 hz)).differentiableAt
        (by simp)
  coefficients := h.coefficients
  tail := h.tail
  perturbation := Cheb.perturbation_of_mixed h.mixed

/-- Conditional on constructing the path data and numerical enclosures. -/
theorem hyperbolic_count_of_analytic_data (h : AnalyticData) :
    (75 : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard :=
  hyperbolic_count_of_return_data h.toReturnData

end
end Quartic75
