import Quartic75.Deep.DPGeometry
import Quartic75.Late.LLWallMarker

/-!
# Derivative bounds relative to the value of the exponential

At the far end of the chord J is extremely small. Keeping J as a
factor in the estimates preserves this decay after differentiation.
-/
namespace DeepChord.WallSize
noncomputable section
open Quartic75 Set Filter LateChord.ArcSize
open scoped Topology
set_option autoImplicit false

variable {s : ℝ}
abbrev turns := Icc (0:ℝ) (55/100)

theorem Jjet_weighted (hs : s ∈ turns) : Jet J s (J s) (2000*J s) (10^7*J s) := by
  have hr : |s| ≤ 55/100 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have he : |s| < 1 := hr.trans_lt (by norm_num)
  have hy : 6/10 ≤ 1-s^2 := by linarith only [pow_le_pow_left₀ hs.1 hs.2 2]
  have hv : |J s| ≤ J s := (abs_of_pos (J_pos s)).le
  let g := fun s => -2*Chart.m*s*J s/(1-s^2)
  have h2 := prod (show |(-2:ℝ)| ≤ 2 by norm_num) m_size
  have hg : |g s| ≤ 2000*J s := by
    unfold g
    exact (Cap75.Geom.divide (prod (prod h2 hr) hv) hy (by norm_num)).trans
      (by linarith only [J_pos s])
  have hs' : Step (fun t => t) s (55/100) 1 := ⟨hr,_,by norm_num,hasDerivAt_id' s⟩
  have hj : Step J s (J s) (2000*J s) := ⟨hv,_,hg,J_der he⟩
  have hb := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub hs'.sq
  have hp : 0 < 1-s^2 := shape_pos he
  have hi : |(1-s^2)⁻¹| ≤ 5/3 := by
    rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
    linarith only [hy]
  have hgd : Step g s (2000*J s) (10^7*J s) := by
    unfold g
    simp only [div_eq_mul_inv]
    exact (((hs'.scale h2).mul hj).mul (hb.inv hp.ne' hi)).mono
      (by linarith only [J_pos s]) (by linarith only [J_pos s])
  refine ⟨hv,g,hgd,?_⟩
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds he)] with t ht
  exact J_der ht

theorem Jjet (hs : s ∈ turns) : Jet J s 1 2000 (10^7) := by
  have hh : J s ≤ 1 := J_le_one (by rw [abs_of_nonneg hs.1]; linarith only [hs.2])
  exact (Jjet_weighted hs).mono hh (by linarith only [hh]) (by linarith only [hh])

#print axioms Jjet_weighted
end
end DeepChord.WallSize
