import Quartic75.Late.LLWallSafe
import Quartic75.Late.LLContact

/-!
# First and second derivatives of the normalized wall contribution

At each moving endpoint the factor τ/K equals J. This replacement
is made before differentiating a second time.
-/
namespace LateChord
open Quartic75 Set Filter WallSize ArcSize MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

private def part (i : Bool) (l : ℝ) := tau l*(∫ t in 0..x i l, R t)
private def edge (i : Bool) (l : ℝ) := J (y i l)*radial (x i l)*deriv (x i) l

namespace Good
variable {l : ℝ} (ht : Good l)
include ht

private theorem xvel (i : Bool) : Step (deriv (x i)) l 1 100 :=
  ⟨ht.x_bound i,_,ht.x2_bound i,(ht.x_der2 i).hasDerivAt⟩

private theorem xjet (i : Bool) : Jet (x i) l 1 1 100 :=
  ⟨(idjet (ht.x_mem i)).val,deriv (x i),ht.xvel i,
    ht.eventually.mono fun _ h => (h.x_der i).hasDerivAt⟩

private theorem yjet (i : Bool) : Jet (y i) l 1 100 (10^8) := by
  have hp := ht.y_size i
  have he : |y i l| ≤ 1 := abs_le.mpr ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  exact ⟨he,deriv (y i),⟨ht.y_bound i,_,ht.y2_bound i,(ht.y_der2 i).hasDerivAt⟩,
    ht.eventually.mono fun _ h => (h.y_der i).hasDerivAt⟩

private theorem markerjet (i : Bool) : Jet (fun t => J (y i t)) l 1 (10^5) (10^12) := by
  have he : y i l ∈ turns :=
    ⟨le_trans (by norm_num) (ht.y_size i).1.le,(ht.y_size i).2.le⟩
  exact ((Jjet he).chain (ht.yjet i)).mono le_rfl (by norm_num) (by norm_num)

private theorem boundjet (i : Bool) :
    Jet (fun t => J (y i t)*B (x i t)) l 120 (10^8) (10^15) := by
  have hb := (Bjet (ht.x_mem i)).chain (ht.xjet i)
  exact ((ht.markerjet i).mul hb).mono (by norm_num) (by norm_num) (by norm_num)

private theorem edgestep (i : Bool) : Step (edge i) l (10^5) (10^11) := by
  have hh := (radstep (ht.x_mem i) (ht.x_pos i).2).chain (ht.xjet i).step
  exact (((ht.markerjet i).step.mul hh).mul (ht.xvel i)).mono (by norm_num) (by norm_num)

private theorem safe0 : Safe l 0 :=
  (ht.endpoint_safe false).seg (ht.endpoint_safe true)
    ⟨by linarith only [ht.left.2],by linarith only [ht.right.1]⟩

private theorem R_integrable (i : Bool) : IntervalIntegrable R volume 0 (x i l) := by
  apply ContinuousOn.intervalIntegrable
  intro t hh
  have hp := ht.safe0.useg (ht.endpoint_safe i) hh
  exact (R_cont (Wall.Qp hp.1) hp.kp).continuousWithinAt

private theorem part_size (i : Bool) : |part i l| ≤ 2*10^5 := by
  have hb : |∫ t in 0..x i l, tau l*R t| ≤ 2*10^5*|x i l-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*R t)
      (fun _ hh => (ht.safe0.useg (ht.endpoint_safe i) (uIoc_subset_uIcc hh)).R_size)
  rw [intervalIntegral.integral_const_mul,sub_zero] at hb
  exact hb.trans (mul_le_of_le_one_right (by norm_num) (ht.xjet i).val)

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

private theorem partjet (i : Bool) : Jet (part i) l (2*10^5) (10^6) (10^12) := by
  have hg := ht.edgestep i
  have hf : Step (part i) l (2*10^5) (10^6) :=
    ⟨ht.part_size i,_,(plus (ht.part_size i) hg.val).trans (by norm_num),ht.part_d i⟩
  exact ⟨ht.part_size i,_,(hf.add hg).mono (by norm_num) (by norm_num),
    ht.eventually.mono fun _ h => h.part_d i⟩

private theorem wall_sum :
    wall l = part true l - part false l + J (y false l)*B (x false l)-J (y true l)*B (x true l) := by
  unfold wall part
  have he := intervalIntegral.integral_add_adjacent_intervals (ht.R_integrable false) ht.R_int
  rw [← he]
  ring

private theorem wjet : Jet wall l (10^7) (10^10) (10^19) := by
  have h := (((ht.partjet true).sub (ht.partjet false)).add (ht.boundjet false)).sub (ht.boundjet true)
  have he : wall =ᶠ[𝓝 l] (fun t => part true t - part false t +
      J (y false t)*B (x false t)-J (y true t)*B (x true t)) :=
    ht.eventually.mono fun _ h => h.wall_sum
  obtain ⟨g,hg,hd⟩ := h.der
  refine ⟨?_,g,hg.mono (by norm_num) (by norm_num),?_⟩
  · rw [ht.wall_sum]
    exact h.val.trans (by norm_num)
  · filter_upwards [hd,he.eventuallyEq_nhds] with t h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂

theorem wall_der : DifferentiableAt ℝ wall l := ht.wjet.step.d_at
theorem wall_der2 : DifferentiableAt ℝ (deriv wall) l := ht.wjet.d2_at
theorem wall_bound : |deriv (deriv wall) l| ≤ 10^19 := ht.wjet.second

#print axioms wall_bound
end Good
end
end LateChord
