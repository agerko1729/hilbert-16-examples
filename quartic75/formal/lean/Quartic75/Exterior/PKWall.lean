import Quartic75.Exterior.PKWallSafe
import Quartic75.Exterior.PKWallMarkerJet

/-!
# Derivatives of the peak wall contribution

The integral can be split at a fixed point between the two contacts.
At either moving contact we replace τ/K by the negative of the marker
before differentiating the boundary contribution.
-/
namespace PKChord
open Quartic75 Set Filter WallSize LateChord.ArcSize MeasureTheory
open LateChord (R B Q_der K_der)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "base" => (-122/1000:ℝ)

private def part (i : Bool) (l : ℝ) := tau l*(∫ t in base..x i l, R t)
private def edge (i : Bool) (l : ℝ) := -Move.marker i l*radial (x i l)*deriv (x i) l

namespace Good
variable {l : ℝ} (ht : Good l)
include ht

private theorem boundjet (i : Bool) :
    Jet (fun t => J t (y i t)*B (x i t)) l 120 (10^9) (10^21) := by
  have hb := (Bjet (ht.x_mem i)).chain (Move.xjet ht i)
  exact ((Move.markerjet ht i).mul hb).mono (by norm_num) (by norm_num) (by norm_num)

private theorem edgestep (i : Bool) : Step (edge i) l (10^9) (10^17) := by
  have hh := (radstep (ht.x_mem i)).chain (Move.xjet ht i).step
  exact (((Move.markerjet ht i).step.neg.mul hh).mul (Move.xvel ht i)).mono (by norm_num) (by norm_num)

private theorem safe0 : Safe l base :=
  (ht.endpoint_safe false).seg (ht.endpoint_safe true)
    ⟨by linarith only [ht.left.2],by linarith only [ht.right.1]⟩

private theorem R_integrable (i : Bool) : IntervalIntegrable R volume base (x i l) := by
  apply ContinuousOn.intervalIntegrable
  intro t hh
  have hp := ht.safe0.useg (ht.endpoint_safe i) hh
  exact (R_cont (Qp hp.1) hp.kn).continuousWithinAt

private theorem part_size (i : Bool) : |part i l| ≤ 2*10^6 := by
  have hb : |∫ t in base..x i l, tau l*R t| ≤ 2*10^6*|x i l-base| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*R t)
      (fun _ hh => (ht.safe0.useg (ht.endpoint_safe i) (uIoc_subset_uIcc hh)).R_size)
  rw [intervalIntegral.integral_const_mul] at hb
  have hc := ht.x_mem i
  have hv : |x i l-base| ≤ 1 := abs_le.mpr ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  exact hb.trans (mul_le_of_le_one_right (by norm_num) hv)

private theorem part_d (i : Bool) : HasDerivAt (part i) (part i l+edge i l) l := by
  let E := {x : ℝ | 0 < Q x ∧ K x < 0}
  have hp : x i l ∈ E := ⟨(ht.wall_data i).1,(ht.wall_data i).2.1⟩
  have hE : IsOpen E := (isOpen_lt continuous_const
      (continuous_iff_continuousAt.mpr (fun t => (Q_der t).continuousAt))).inter
    (isOpen_lt (continuous_iff_continuousAt.mpr (fun t => (K_der t).continuousAt)) continuous_const)
  have he : ContinuousOn R E := fun _ h => (R_cont h.1 h.2).continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right (ht.R_integrable i)
    (he.stronglyMeasurableAtFilter hE _ hp) (R_cont hp.1 hp.2)
  have hz : tau l*R (x i l) = -Move.marker i l*radial (x i l) := by
    have hk := ht.k_end i
    rw [k,div_eq_iff (J_pos _ _).ne'] at hk
    rw [hk,R_eq,Move.marker]
    field_simp [hp.2.ne]
  apply ((Real.hasDerivAt_exp l).mul (hd.comp l (ht.x_der i).hasDerivAt)).congr_deriv
  change _ + tau l*(R (x i l)*deriv (x i) l) = _
  rw [← mul_assoc,hz]
  rfl

private theorem partjet (i : Bool) : Jet (part i) l (2*10^6) (10^10) (10^18) := by
  have hg := ht.edgestep i
  have hf : Step (part i) l (2*10^6) (10^10) :=
    ⟨ht.part_size i,_,(plus (ht.part_size i) hg.val).trans (by norm_num),ht.part_d i⟩
  exact ⟨ht.part_size i,_,(hf.add hg).mono (by norm_num) (by norm_num),
    ht.eventually.mono fun _ h => h.part_d i⟩

private theorem wall_sum :
    wall l = part true l - part false l + J l (y true l)*B (x true l)-J l (y false l)*B (x false l) := by
  unfold wall part
  have he := intervalIntegral.integral_add_adjacent_intervals (ht.R_integrable false) ht.R_int
  rw [← he]
  ring

private theorem wjet : Jet wall l (10^7) (10^11) (10^34) := by
  have h := (((ht.partjet true).sub (ht.partjet false)).add (ht.boundjet true)).sub (ht.boundjet false)
  have he : wall =ᶠ[𝓝 l] (fun t => part true t - part false t +
      J t (y true t)*B (x true t)-J t (y false t)*B (x false t)) :=
    ht.eventually.mono fun _ h => h.wall_sum
  obtain ⟨g,hg,hd⟩ := h.der
  refine ⟨?_,g,hg.mono (by norm_num) (by norm_num),?_⟩
  · rw [ht.wall_sum]
    exact h.val.trans (by norm_num)
  · filter_upwards [hd,he.eventuallyEq_nhds] with t h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂

theorem wall_der : DifferentiableAt ℝ wall l := ht.wjet.step.d_at
theorem wall_der2 : DifferentiableAt ℝ (deriv wall) l := ht.wjet.d2_at
theorem wall_bound : |deriv (deriv wall) l| ≤ 10^34 := ht.wjet.second

#print axioms wall_bound
end Good
end
end PKChord
