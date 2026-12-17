import Quartic77.Upper.Detect.Pulse
import Quartic77.Upper.Detect.Basics

/-! Joining primitive differences at the two transverse crossings. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
namespace Pulse
variable {T : ℝ} {f : ℝ → ℝ} (w : Pulse T f)
def run := w.a < w.b
def live (t : ℝ) := t∈Ico w.a w.b
def clamp (t : ℝ) := min w.b (max w.a t)
def subarc (h : ℝ → ℝ) (t : ℝ) := h (w.clamp t)
theorem min_in (t : ℝ) : w.clamp t ∈ Icc w.a w.b := ⟨le_min w.ab (le_max_left _ _),min_le_left _ _⟩
theorem subarc_end (h : ℝ → ℝ) : w.subarc h T-w.subarc h 0 = h w.b-h w.a := by
  rw [subarc,subarc,clamp,clamp,max_eq_left w.ha,min_eq_right w.ab,min_eq_left (w.hb.trans (le_max_right _ _))]
theorem live_run {t : ℝ} (hl : w.live t) : w.run := hl.1.trans_lt hl.2
theorem contains {t : ℝ} (hl : w.run) (ht : t∈Icc w.a w.b) : 0 ≤ f t := by
  rcases ht.1.eq_or_lt with rfl|h
  · exact (w.ends hl).1.ge
  rcases ht.2.eq_or_lt with rfl|h'
  · exact (w.ends hl).2.1.ge
  exact ((w.good t ⟨w.ha.trans ht.1,ht.2.trans w.hb⟩).mpr ⟨h,h'⟩).le
theorem positive {t : ℝ} (ht : w.live t) : 0 ≤ f t :=
  w.contains (w.live_run ht) ⟨ht.1,ht.2.le⟩
theorem negative {t : ℝ} (ht : t∈Icc 0 T) (hf : ¬ w.live t) : f t ≤ 0 :=
  le_of_not_gt (fun h => hf (Ioo_subset_Ico_self ((w.good t ht).mp h)))
theorem silent {t : ℝ} (ht : t∈Icc 0 T) (hf : ¬ w.run) : f t < 0 :=
  lt_of_le_of_ne (w.negative ht (fun hg => hf (w.live_run hg))) (fun he => hf (w.touch t ht he))
theorem still (hf : ¬ w.run) : w.a=w.b := le_antisymm w.ab (le_of_not_gt hf)
theorem cont {h : ℝ → ℝ} (hf : w.run → ∀ t∈Icc w.a w.b, ContinuousAt h t) :
    Continuous (w.subarc h) := by
  by_cases hr : w.run
  · have hc : ContinuousOn h (Icc w.a w.b) := fun t ht => (hf hr _ ht).continuousWithinAt
    exact hc.comp_continuous (continuous_const.min (continuous_const.max continuous_id)) w.min_in
  have hg : w.subarc h = fun _ => h w.b := by
    funext t;rw [subarc,clamp,w.still hr,min_eq_left (le_max_left _ _)]
  rw [hg];exact continuous_const

theorem awake {h : ℝ → ℝ} {t r : ℝ} (ht : w.live t) (hd : HasDerivAt h r t) :
    HasDerivWithinAt (w.subarc h) r (Ici t) t := by
  have he : w.subarc h =ᶠ[𝓝[≥] t] h := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds] with i hi hj
    rw [subarc,clamp,max_eq_right (ht.1.trans hi),min_eq_right hj.le]
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_Ici.mpr le_rfl))

theorem asleep {h : ℝ → ℝ} {t : ℝ} (ht : ¬w.live t) :
    HasDerivWithinAt (w.subarc h) 0 (Ici t) t := by
  by_cases hv : t < w.a
  · have he : w.subarc h =ᶠ[𝓝 t] (fun _ => h w.a) := by
      filter_upwards [eventually_lt_nhds hv] with i hi
      rw [subarc,clamp,max_eq_left hi.le,min_eq_right w.ab]
    exact ((hasDerivAt_const t _).congr_of_eventuallyEq he).hasDerivWithinAt
  have hb : w.b ≤ t := le_of_not_gt (fun h => ht ⟨le_of_not_gt hv,h⟩)
  have he : w.subarc h =ᶠ[𝓝[≥] t] (fun _ => h w.b) := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    rw [subarc,clamp,min_eq_left ((hb.trans hi).trans (le_max_right _ _))]
  exact (hasDerivAt_const t _).hasDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_Ici.mpr le_rfl))
end Pulse
end Detect

end
end Quartic77.Upper
