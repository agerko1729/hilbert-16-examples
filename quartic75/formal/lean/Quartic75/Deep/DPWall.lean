import Quartic75.Deep.DPWallSafe
import Quartic75.Deep.DPEdge
import Quartic75.Deep.DPWallInt

/-!
# First and second derivatives of the normalized wall contribution

At each moving endpoint the factor τ/K equals J. This replacement
is made before differentiating a second time.
-/
namespace DeepChord
open Quartic75 Set Filter WallSize LateChord.ArcSize MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

private def part (i : Bool) (l : ℝ) := tau l*(∫ t in 0..x i l, R t)
namespace Good
variable {l : ℝ} (ht : Good l)
include ht

private theorem safe0 : Safe l 0 :=
  (ht.endpoint_safe false).seg (ht.endpoint_safe true)
    ⟨by linarith only [ht.left.2],by linarith only [ht.right.1]⟩

private theorem R_integrable (i : Bool) : IntervalIntegrable R volume 0 (x i l) := by
  apply ContinuousOn.intervalIntegrable
  intro t hh
  have hp := ht.safe0.useg (ht.endpoint_safe i) hh
  exact (R_cont (Wall.Qp hp.1) hp.kp).continuousWithinAt

private theorem part_size (i : Bool) : |part i l| ≤ 10^10*tau l := by
  have hb : |∫ t in 0..x i l, R t| ≤ 10^10 := by
    apply log_bound
    intro t hh
    have hs := ht.safe0.useg (ht.endpoint_safe i) hh
    exact ⟨hs.1,by linarith only [hs.2,ht.small.1]⟩
  rw [part,abs_mul,abs_of_pos (tau_pos l),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (tau_pos l).le

private theorem part_d (i : Bool) : HasDerivAt (part i) (part i l+edge i l) l := by
  have hp := ht.x_pos i
  let E := {x : ℝ | 0 < Q x ∧ 0 < K x}
  have hE : IsOpen E := (isOpen_lt continuous_const
      (continuous_iff_continuousAt.mpr (fun t => (Q_der t).continuousAt))).inter
    (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr (fun t => (K_der t).continuousAt)))
  have he : ContinuousOn R E := fun _ h => (R_cont h.1 h.2).continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right (ht.R_integrable i)
    (he.stronglyMeasurableAtFilter hE _ hp) (R_cont hp.1 hp.2)
  have hz : tau l*R (x i l) = J (y i l)*radial (x i l) := by
    have hk := ht.k_end i
    rw [k,div_eq_iff (J_pos _).ne'] at hk
    rw [hk,R_eq]
    field_simp [hp.2.ne']
  apply ((Real.hasDerivAt_exp l).mul (hd.comp l (ht.x_der i).hasDerivAt)).congr_deriv
  change _ + tau l*(R (x i l)*deriv (x i) l) = _
  rw [← mul_assoc,hz]
  rfl

private theorem partjet (i : Bool) : Jet (part i) l (10^10*tau l) (10^11*tau l) (10^19*tau l) := by
  have hg := ht.edgestep i
  have hf : Step (part i) l (10^10*tau l) (10^11*tau l) :=
    ⟨ht.part_size i,_,(plus (ht.part_size i) hg.val).trans (by linarith only [tau_pos l]),ht.part_d i⟩
  exact ⟨ht.part_size i,_,(hf.add hg).mono (by linarith only [tau_pos l]) (by linarith only [tau_pos l]),
    ht.eventually.mono fun _ h => h.part_d i⟩

private theorem wall_sum :
    wall l = part true l - part false l + J (y false l)*B (x false l)-J (y true l)*B (x true l) := by
  unfold wall part
  have he := intervalIntegral.integral_add_adjacent_intervals (ht.R_integrable false) ht.R_int
  rw [← he]
  ring

private theorem wjet : Jet wall l
    (10^10*tau l+10^10*tau l+J (y false l)*120+J (y true l)*120)
    (10^16*tau l) (10^27*tau l) := by
  have h := (((ht.partjet true).sub (ht.partjet false)).add (ht.boundjet false)).sub (ht.boundjet true)
  have he : wall =ᶠ[𝓝 l] (fun t => part true t - part false t +
      J (y false t)*B (x false t)-J (y true t)*B (x true t)) :=
    ht.eventually.mono fun _ h => h.wall_sum
  obtain ⟨g,hg,hd⟩ := h.der
  refine ⟨?_,g,hg.mono (by linarith only [tau_pos l]) (by linarith only [tau_pos l]),?_⟩
  · rw [ht.wall_sum]
    exact h.val
  · filter_upwards [hd,he.eventuallyEq_nhds] with t h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂

theorem wall_der : DifferentiableAt ℝ wall l := ht.wjet.step.d_at
theorem wall_der2 : DifferentiableAt ℝ (deriv wall) l := ht.wjet.d2_at
theorem wall_bound : |deriv (deriv wall) l| ≤ 10^27*tau l := ht.wjet.second

#print axioms wall_bound
end Good
end
end DeepChord
