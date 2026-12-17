import Quartic75.Tangency.DYForm
import Quartic75.Tangency.DYWallChart

/-!
# The real short-chord integral in the signed height coordinate

The change of variables uses the local analytic inverse constructed
at the certified contact. Both orientations give the same formula
with limits -v and v.
-/

namespace Dyadic.ChordForm
open ChordFormula Quartic75 Filter Set MeasureTheory
open scoped Topology
noncomputable section

def wallPoint (r : ℝ) := Contact.xi + RealWall.inverse r

def I (r s : ℝ) := integrand (wallPoint r) s * deriv RealWall.inverse r

theorem I_zero (r : ℝ) : I r 0 = 0 := by simp [I, integrand_zero]

theorem wallPoint_zero : wallPoint 0 = Contact.xi := by
  simp [wallPoint, RealWall.inverse_zero]

private structure InChart (r : ℝ) : Prop where
  bounds : wallPoint r ∈ Ioo (0:ℝ) (1/100)
  analytic : AnalyticAt ℝ RealWall.inverse r
  height : Contact.height (wallPoint r) = Chart.T - r^2
  pos : 0 < r → Contact.xi < wallPoint r
  neg : r < 0 → wallPoint r < Contact.xi

private theorem near_chart : ∀ᶠ r in 𝓝 (0:ℝ), InChart r := by
  have hl : 0 < wallPoint 0 := by rw [wallPoint_zero]; linarith only [xi_range.1]
  have hr : wallPoint 0 < 1/100 := by rw [wallPoint_zero]; linarith only [xi_range.2]
  have hc : ContinuousAt wallPoint 0 :=
    continuousAt_const.add RealWall.inverse_analytic.continuousAt
  filter_upwards [hc.eventually (Ioo_mem_nhds hl hr),
    RealWall.inverse_analytic.eventually_analyticAt, RealWall.height_inverse,
    RealWall.inverse_sign] with r hb ha hh hs
  exact ⟨hb, ha, hh, fun h => lt_add_of_pos_right _ (hs.1.mpr h),
    fun h => add_lt_of_neg_right _ (hs.2.mpr h)⟩

private theorem segment_near :
    ∀ᶠ v in 𝓝 (0:ℝ), |v| < 3/1000 ∧ ∀ r ∈ uIcc (-v) v, InChart r := by
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp near_chart
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min ε (3/1000), lt_min hε (by norm_num), ?_⟩
  intro v hv
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hv
  refine ⟨hv.2, ?_⟩
  intro r hr
  apply hs
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hv.1
  apply abs_le.mpr
  rcases mem_uIcc.mp hr with h | h <;>
    constructor <;> linarith only [h.1,h.2,le_abs_self v,neg_le_abs v]

private theorem InChart.derivative {r : ℝ} (h : InChart r) :
    HasDerivAt wallPoint (deriv RealWall.inverse r) r :=
  h.analytic.differentiableAt.hasDerivAt.const_add _

private theorem InChart.offset {r : ℝ} (h : InChart r) (v : ℝ) :
    offset v (wallPoint r) = v^2-r^2 := by
  rw [ChordForm.offset, h.height, Chord.energy]
  ring

private theorem pair_of_chart {v : ℝ} (hv : 0 < v) (ha : InChart (-v)) (hb : InChart v) :
    Contacts v (wallPoint (-v)) (wallPoint v) := by
  refine ⟨ha.bounds.1, ha.neg (neg_neg_of_pos hv), hb.pos hv, hb.bounds.2, ?_, hb.height⟩
  simpa only [Chord.energy, neg_sq] using ha.height

theorem contacts_near :
    ∀ᶠ v in 𝓝 (0:ℝ), 0 < v → Contacts v (wallPoint (-v)) (wallPoint v) := by
  filter_upwards [segment_near] with v h hv
  exact pair_of_chart hv (h.2 _ left_mem_uIcc) (h.2 _ right_mem_uIcc)

private theorem positive_change {v : ℝ} (hv : 0 < v) (hv' : v ≤ 3/1000)
    (hs : ∀ r ∈ uIcc (-v) v, InChart r) :
    chord v = ∫ r in -v..v, I r (v^2-r^2) := by
  have hp := pair_of_chart hv (hs _ left_mem_uIcc) (hs _ right_mem_uIcc)
  rw [chord_reduced hv hv' hp]
  have hd : ContinuousOn (deriv RealWall.inverse) (uIcc (-v) v) :=
    fun r hr => (hs r hr).analytic.deriv.continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x => integrand x (offset v x)) (wallPoint '' uIcc (-v) v) := by
    rintro _ ⟨r,hr,rfl⟩
    exact (wall_cont (v := v) (Ioo_subset_Icc_self (hs r hr).bounds)).2.continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun r hr => (hs r hr).derivative) hd hg]
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [Function.comp_apply, I, (hs r hr).offset]

/-- Both the positive contour and its odd extension transform to
the signed interval with the height excess v²-r². -/
theorem chord_change :
    ∀ᶠ v in 𝓝 (0:ℝ), chord v = ∫ r in -v..v, I r (v^2-r^2) := by
  filter_upwards [segment_near] with v h
  rcases lt_trichotomy v 0 with hn | rfl | hp
  · have hh : ∀ r ∈ uIcc (-(-v)) (-v), InChart r := by
      rw [neg_neg, uIcc_comm]
      exact h.2
    have he := positive_change (neg_pos.mpr hn) (neg_le_abs v |>.trans h.1.le) hh
    rw [chord_neg, neg_neg, neg_sq, intervalIntegral.integral_symm (-v) v] at he
    exact neg_inj.mp he
  · simp [chord_zero]
  · exact positive_change hp ((le_abs_self v).trans h.1.le) h.2

theorem change_continuous :
    ∀ᶠ v in 𝓝 (0:ℝ), ContinuousOn (fun r => I r (v^2-r^2)) (uIcc (-v) v) := by
  filter_upwards [segment_near] with v h
  have hc : ContinuousOn
      (fun r => integrand (wallPoint r) (offset v (wallPoint r)) * deriv RealWall.inverse r)
      (uIcc (-v) v) := by
    intro r hr
    have hs := h.2 r hr
    have hg := (wall_cont (v := v) (Ioo_subset_Icc_self hs.bounds)).2
    exact ((hg.comp hs.derivative.continuousAt).mul
      hs.analytic.deriv.continuousAt).continuousWithinAt
  apply hc.congr
  intro r hr
  simp only [I, (h.2 r hr).offset]


end
end Dyadic.ChordForm
