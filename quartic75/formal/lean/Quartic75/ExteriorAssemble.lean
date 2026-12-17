import Quartic75.ExteriorVariation
import Quartic75.ChartBounds
import Quartic75.Main

/-!
# Assemble the exterior estimates for the rational quartic

The numerical bounds apply only to the limiting contours. Local
passages in the auxiliary plane identify those contours with the
appropriate normalization and give the geometric integral estimates.
The return comparisons, regularity, positive multiplier and parameter
conditions in `ReturnData` then follow. This file does not construct
the passages or certify the numerical bounds.
-/

noncomputable section
namespace Quartic75
open Set Exterior ExteriorVariation

local notation "δ" => Cheb.tolerance
local notation "σ" => Cheb.sigma
local notation "m" => Chart.m
local notation "C" => Chart.C
local notation "T" => Chart.T
local notation "a" => Cheb.ordinary

/-- Upper central test as a function of the logarithmic energy. -/
def upperTest (I : Fin 6 → ℝ → ℝ) : ℝ → ℝ := test (I 1) m 1

/-- Taylor, sign and curvature estimates for the limiting chord test. -/
structure ChordNumerics (V : ℝ → ℝ) (d : Fin 8 → ℝ) : Prop where
  coefficients : ChordSigns.encloses d
  tail : ∀ u ∈ Ioo (1/20) 6,
    |10^386 * Chord.G V T (a*u) / u^3 - ChordSigns.test d false u| ≤ 1/10^17
  slopeTail : ∀ u ∈ Ioo (1/20) 6,
    |10^386 * a * deriv (Chord.G V T) (a*u) / u^2 - ChordSigns.test d true u| ≤ 1/10^17
  left : ∀ j, Chord.rising (.inl j) * Chord.G V T (ChordSigns.left j) < -(1/10^165)
  right : ∀ j, 1/10^165 < Chord.rising (.inl j) * Chord.G V T (ChordSigns.right j)
  diff2 : ∀ j v, v ∈ Icc (ChordSigns.left j) (ChordSigns.right j) →
    DifferentiableAt ℝ (deriv (Chord.G V T)) v
  curvature : ∀ j v, v ∈ Icc (ChordSigns.left j) (ChordSigns.right j) →
    |deriv (deriv (Chord.G V T)) v| ≤ 2*10^22

/-- Bounds on the limiting integrals alone. These include signed-height
slopes and the Taylor remainder near tangency. -/
structure ExteriorNumerics (I : Fin 6 → ℝ → ℝ) : Prop where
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
  chord : ∃ d, ChordNumerics (upperTest I) d

/-- Inputs for the exterior part of the count. Each passage uses the
same return function as its section. The nominal contour matching
for a chord includes the opposite signs on the two sides of the cut.
The closed intervals include the endpoints used for the sign test. -/
structure VerifiedExterior (P : Fin 7 → ℝ → ℝ) (I : Fin 6 → ℝ → ℝ) : Prop where
  numerical : ExteriorNumerics I
  low : ∀ k F, F ∈ Icc (Low.left k) (Low.right k) →
    Nonempty (Passage (P (Low.family k).castSucc) (test (I (Low.family k)) m (i (Low.family k))) F)
  late : ∀ k F, F ∈ Icc (Late.left m C k) (Late.right m C k) →
    Nonempty (Passage (P (Late.family k).castSucc) (test (I (Late.family k)) m (i (Late.family k))) F)
  chord : ∀ f k v, v ∈ Icc (Chord.low a k) (Chord.high a k) →
    Nonempty (Passage (P (Chord.family f).castSucc) (Chord.limit (upperTest I) f) (Chord.energy T v))

namespace VerifiedExterior
variable {P : Fin 7 → ℝ → ℝ} {I : Fin 6 → ℝ → ℝ}

theorem lowBounds (h : VerifiedExterior P I) (k : Fin 18) :
    Low.Bounds m δ (I (Low.family k)) (displacement σ P (Low.family k)) k := by
  have H := compare_band (h.low k)
  refine ⟨?_,h.numerical.lowLeft k,h.numerical.lowRight k,?_,?_,?_,?_,h.numerical.lowSlope k⟩
  · exact fun F hF => (H F hF).diffD.continuousAt.continuousWithinAt
  · exact fun F hF => (H F hF).value.le
  · exact fun F hF => (H F (Ioo_subset_Icc_self hF)).diffD
  · exact fun F hF => height_diff Chart.m_pos.ne' (i_ne_zero _) (H F (Ioo_subset_Icc_self hF)).diffV
  · exact fun F hF => (H F (Ioo_subset_Icc_self hF)).slope.le

theorem lateBounds (h : VerifiedExterior P I) : Late.Estimates m C δ (displacement σ P) I := by
  have H (k : Fin 17) := compare_band (h.late k)
  refine ⟨Chart.m_bounds.1, Chart.late_small, Chart.late_start, h.numerical.lateLeft,
    h.numerical.lateRight, h.numerical.lateSlope, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k F hF => (H k F hF).diffD.continuousAt.continuousWithinAt
  · exact fun k F hF => (H k F (Ioo_subset_Icc_self hF)).diffD
  · exact fun k F hF => height_diff Chart.m_pos.ne' (i_ne_zero _) (H k F (Ioo_subset_Icc_self hF)).diffV
  · exact fun k F hF => (H k F hF).value.le
  · exact fun k F hF => (H k F (Ioo_subset_Icc_self hF)).slope.le

theorem chordBounds (h : VerifiedExterior P I) :
    ∃ d, Chord.Bounds m C T a δ (displacement σ P) (upperTest I) d := by
  obtain ⟨d,hc⟩ := h.numerical.chord
  have H (f : Fin 2) (k : Chord.Window) (v : ℝ) (hv : v ∈ Icc (Chord.low a k) (Chord.high a k)) :=
    compare_at (h.chord f k v hv)
  refine ⟨d,Chart.m_pos, Chart.chord_start, Chart.chord_scale.1, Chart.chord_scale.2,
    Chart.chord_small, hc.coefficients, hc.tail, hc.slopeTail, hc.left, hc.right, hc.diff2,
    hc.curvature, ?_, ?_, ?_, ?_⟩
  · intro k v hv
    have he : Chord.limit (upperTest I) 1 = upperTest I := by
      ext F
      simp [Chord.limit, Chord.side]
    rw [← he]
    exact (H 1 k v hv).diffV
  · exact fun f k v hv => (H f k v hv).diffD
  · exact fun f k v hv => (H f k v hv).value.le
  · exact fun f k v hv => (H f k v hv).slope.le

theorem toEstimates (h : VerifiedExterior P I) :
    Exterior.Estimates m C T a δ (displacement σ P) I :=
  ⟨h.lowBounds,h.lateBounds,h.chordBounds⟩

lemma at_mark (h : VerifiedExterior P I) {k : Fin 6} {F : ℝ} (hF : F ∈ Chart.marks k.castSucc) :
    ∃ V, Nonempty (Passage (P k.castSucc) V F) := by
  rw [Chart.marks, windows_castSucc] at hF
  rcases hF with (hl|hr)|hc
  · obtain ⟨j,hj,hx⟩ := hl
    change k = _ at hj
    rw [hj]
    exact ⟨_,h.low j F (Ioo_subset_Icc_self hx)⟩
  · obtain ⟨j,hj,hx⟩ := hr
    change k = _ at hj
    rw [hj]
    exact ⟨_,h.late j F (Ioo_subset_Icc_self hx)⟩
  · obtain ⟨f,j,v,hv,hp⟩ := hc
    obtain ⟨hk,hx⟩ := Prod.mk.inj hp
    rw [hk,hx]
    exact ⟨_,h.chord f j v (Ioo_subset_Icc_self hv)⟩

theorem positive (h : VerifiedExterior P I) (k : Fin 6) (F : ℝ) (hF : F ∈ Chart.marks k.castSucc) :
    0 < deriv (P k.castSucc) F := by
  obtain ⟨V,H⟩ := h.at_mark hF
  exact (compare_at H).positive

theorem smooth (h : VerifiedExterior P I) (k : Fin 6) (F : ℝ) (hF : F ∈ Chart.marks k.castSucc) :
    ContDiffAt ℝ 1 (P k.castSucc) F := by
  obtain ⟨V,H⟩ := h.at_mark hF
  exact (compare_at H).smooth

end VerifiedExterior
end Quartic75
