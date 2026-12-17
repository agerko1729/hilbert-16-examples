import Quartic75.Tangency.DYCertified
import Quartic75.Tangency.DYShift
import Quartic75.Tangency.DYFullSeries
import Quartic75.Analytic

/-!
# Conditional count using the common chord series

The two expansions use the same odd coefficients. This module uses
the finite recurrence, kernel enclosures and series estimates.
Fields with geometric, integral and analytic content remain hypotheses.
-/
noncomputable section
namespace Quartic75
open Set Exterior ExteriorVariation
local notation "m" => Chart.m
local notation "C" => Chart.C
local notation "T" => Chart.T
local notation "a" => Cheb.ordinary

/-- Exterior integrals and passages. No small-chord tests are inputs. -/
structure ExteriorInputs (P : Fin 7 → ℝ → ℝ) (I : Fin 6 → ℝ → ℝ) : Prop where
  lowLeft : ∀ k, Low.margin k <
    -Low.orientation k * test (I (Low.family k)) m (i (Low.family k)) (Low.left k)
  lowRight : ∀ k, Low.margin k <
    Low.orientation k * test (I (Low.family k)) m (i (Low.family k)) (Low.right k)
  lowSlope : ∀ k F, F ∈ Ioo (Low.left k) (Low.right k) →
    if (Low.row k).val < 5
    then 1000 < Low.orientation k * deriv (test (I (Low.family k)) m (i (Low.family k))) F
    else 1/10^5 < Low.orientation k * deriv (I (Low.family k)) (height m (i (Low.family k)) F)
  lateLeft : ∀ k, Late.signed m I k (Late.left m C k) < -Late.valueMargin
  lateRight : ∀ k, Late.valueMargin < Late.signed m I k (Late.right m C k)
  lateSlope : ∀ k F, F ∈ Ioo (Late.left m C k) (Late.right m C k) →
    Late.slopeMargin < |deriv (I (Late.family k)) (height m (i (Late.family k)) F)|
  wide : Dyadic.Series.WideEstimates (Chord.G (upperTest I) T)
  low : ∀ k F, F ∈ Icc (Low.left k) (Low.right k) →
    Nonempty (Passage (P (Low.family k).castSucc) (test (I (Low.family k)) m (i (Low.family k))) F)
  late : ∀ k F, F ∈ Icc (Late.left m C k) (Late.right m C k) →
    Nonempty (Passage (P (Late.family k).castSucc) (test (I (Late.family k)) m (i (Late.family k))) F)
  chord : ∀ f k v, v ∈ Icc (Chord.low a k) (Chord.high a k) →
    Nonempty (Passage (P (Chord.family f).castSucc) (Chord.limit (upperTest I) f) (Chord.energy T v))


structure ContactData where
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
  exterior : ExteriorInputs P I
  M : ℝ → ℝ
  D : ℕ → ℝ
  /-- Match the limiting test on the upper side to the real contour integral. -/
  contour : ∀ v ∈ Ioo 0 (6*a), Chord.G (upperTest I) T v = Dyadic.ChordForm.chord v
  fullSum : ∀ u ∈ Ioo 0 (2*a), HasSum (fun n => Dyadic.FullSeries.term D Actual.c n u)
    (M (u^2) / (2*Real.pi))
  evenBound : ∀ n, 12 ≤ n → |D n| ≤ 10^32 * 200000^n
  quadrature : ∀ i, |Dyadic.FullSeries.even D i - Shift.evenTarget i| ≤ Shift.evenBound i
  mixed : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10),
    ∃ A, Cheb.Mixed Chart.T s (P (Fin.last 6)) M A

theorem ContactData.expansion (h : ContactData) :
    Dyadic.Series.Expansion (Chord.G (upperTest h.I) T) Actual.c := by
  refine ⟨Actual.expansion.first,Actual.expansion.cauchy,?_⟩
  intro v hv
  rw [h.contour v hv]
  exact Actual.expansion.sum v hv

theorem ContactData.exteriorBounds (h : ContactData) : VerifiedExterior h.P h.I :=
  let e := h.exterior
  ⟨⟨e.lowLeft, e.lowRight, e.lowSlope, e.lateLeft, e.lateRight, e.lateSlope,
    ⟨_, Dyadic.Series.chordNumerics h.expansion e.wide⟩⟩, e.low, e.late, e.chord⟩

def ContactData.toAnalyticData (h : ContactData) : AnalyticData where
  P := h.P
  band := h.band
  calibration := h.calibration
  side := h.side
  cut := h.cut
  full := h.full
  ray := h.ray
  I := h.I
  exterior := h.exteriorBounds
  M := h.M
  p := Shift.centered (Dyadic.FullSeries.even h.D) FullOdd.normalized
  E := Dyadic.FullSeries.remainder h.D Actual.c
  coefficients := Shift.coefficients _ h.quadrature
  tail := Dyadic.FullSeries.tail (Dyadic.FullSeries.of_chord h.expansion h.evenBound h.fullSum)
    (Shift.centered_poly _ _)
  mixed := h.mixed

/-- This theorem proves the count if the displayed data are supplied. -/
theorem hyperbolic_count_of_contact_data (h : ContactData) :
    (75 : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard :=
  hyperbolic_count_of_analytic_data h.toAnalyticData

end Quartic75
