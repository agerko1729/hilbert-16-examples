import Quartic75.Late.LLWallMarker
import Quartic75.Exterior.PESizes

/-! # Acceleration bounds for both moving pairs -/
namespace PeakEarly
noncomputable section
open Quartic75 Filter LateChord.ArcSize
open scoped Topology
open PKChord.Move (gap det)
open PKChord (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

namespace Sizes
private theorem accel {v n D : ℝ → ℝ} (hv : DifferentiableAt ℝ v F) (hs : |deriv v F| ≤ 2)
    (he : deriv v =ᶠ[𝓝 F] fun z => n (v z)/D (v z)) (hp : 1 ≤ |D (v F)|)
    (hn : Step n (v F) (10^5) (10^5)) (hd : Step D (v F) (10^5) (10^5)) :
    DifferentiableAt ℝ (deriv v) F ∧ |deriv (deriv v) F| ≤ 10^8 := by
  have hne := abs_pos.mp (lt_of_lt_of_le zero_lt_one hp)
  have h1 := hn.d_at.hasDerivAt.comp F hv.hasDerivAt
  have h2 := hd.d_at.hasDerivAt.comp F hv.hasDerivAt
  have h3 := (h1.div h2 hne).congr_of_eventuallyEq he
  refine ⟨h3.differentiableAt,?_⟩
  have hc : (fun z => deriv v z * D (v z)) =ᶠ[𝓝 F] (fun z => n (v z)) := by
    filter_upwards [he,h2.continuousAt.eventually_ne hne] with z hx hy
    exact (eq_div_iff hy).mp hx
  have h4 := (h3.differentiableAt.hasDerivAt.mul h2).unique (h1.congr_of_eventuallyEq hc)
  have h5 : deriv (deriv v) F * D (v F) = deriv n (v F)*deriv v F -
      deriv v F*(deriv D (v F)*deriv v F) := by
    dsimp only [Function.comp_apply] at h4
    linarith only [h4]
  have h6 := LateChord.Wall.bs (prod hn.first hs) (prod hs (prod hd.first hs))
  rw [← h5,abs_mul] at h6
  linarith only [h6,mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv (deriv v) F))]

private theorem turns (hu : 0 ≤ u) (hv : u < A) :
    Step (fun z => m*gap z*z) u (10^5) (10^5) ∧ Step det u (10^5) (10^5) := by
  have hx : Step (fun z => z) u 1 1 :=
    ⟨(abs_of_nonneg hu).le.trans (hv.trans Locate.crest.2).le,1,by norm_num,hasDerivAt_id' u⟩
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak75.Coords.q_pos]; linarith only [Peak75.q_bounds.2]
  have hh : |gap u| ≤ 13 := by
    rw [abs_of_pos (Locate.pos_gap hv),Locate.gap_eq]
    linarith only [mul_le_mul_of_nonneg_left (show A-u ≤ 1 by linarith only [hu,Locate.crest.2])
      Peak75.Coords.q_pos.le,Peak75.q_bounds.2]
  have hj : Step gap u 13 13 := ⟨hh,-q,by rwa [abs_neg],PKChord.Move.gap_der _⟩
  have hk := hj.scale m_size
  exact ⟨(hk.mul hx).mono (by norm_num) (by norm_num),
    (hk.sub (hx.scale hq)).mono (by norm_num) (by norm_num)⟩

private theorem walls (hu : u ∈ band) :
    Step (fun z => m*Q z*K z) u (10^5) (10^5) ∧ Step den u (10^5) (10^5) := by
  have hq := (qjet hu).step
  have hk := (kjet hu).step
  have h1 := (hq.scale m_size).mul hk
  have h2 := (hq.mul (kstep hu)).add ((hk.scale m_size).mul (qstep hu))
  exact ⟨h1.mono (by norm_num) (by norm_num),h2.mono (by norm_num) (by norm_num)⟩

end Sizes

namespace Good
variable (ht : Good F)
include ht

private theorem a_est : DifferentiableAt ℝ (deriv a) F ∧ |deriv (deriv a) F| ≤ 10^8 := by
  have hh := Sizes.turns (Locate.pos_a ht).le (ht.turns.order.trans ht.crest.2)
  have hp : 1 ≤ |det (a F)| := (Locate.a_lower ht).1.trans (le_abs_self _)
  exact Sizes.accel ht.a_der.differentiableAt ht.a_bound
    (ht.eventually.mono fun _ hs => hs.a_der.deriv) hp hh.1 hh.2

theorem a_der2 : DifferentiableAt ℝ (deriv a) F := ht.a_est.1
theorem a2_bound : |deriv (deriv a) F| ≤ 10^8 := ht.a_est.2

private theorem b_est : DifferentiableAt ℝ (deriv b) F ∧ |deriv (deriv b) F| ≤ 10^8 := by
  have hh := Sizes.turns (Locate.pos_b ht).le ht.crest.2
  have hp : 1 ≤ |det (b F)| := by linarith only [Locate.b_upper ht,neg_le_abs (det (b F))]
  exact Sizes.accel ht.b_der.differentiableAt (ht.b_bound.trans (by norm_num))
    (ht.eventually.mono fun _ hs => hs.b_der.deriv) hp hh.1 hh.2

theorem b_der2 : DifferentiableAt ℝ (deriv b) F := ht.b_est.1
theorem b2_bound : |deriv (deriv b) F| ≤ 10^8 := ht.b_est.2

private theorem l_est : DifferentiableAt ℝ (deriv l) F ∧ |deriv (deriv l) F| ≤ 10^8 := by
  have hh := Sizes.walls (Sizes.lmem ht)
  have hp : 1 ≤ |den (l F)| := by linarith only [(Locate.l_upper ht).1,neg_le_abs (den (l F))]
  exact Sizes.accel ht.l_der.differentiableAt ht.l_bound
    (ht.eventually.mono fun _ hs => hs.l_der.deriv) hp hh.1 hh.2

theorem l_der2 : DifferentiableAt ℝ (deriv l) F := ht.l_est.1
theorem l2_bound : |deriv (deriv l) F| ≤ 10^8 := ht.l_est.2

private theorem r_est : DifferentiableAt ℝ (deriv r) F ∧ |deriv (deriv r) F| ≤ 10^8 := by
  have hh := Sizes.walls (Sizes.rmem ht)
  have hp : 1 ≤ |den (r F)| := (Locate.r_lower ht).trans (le_abs_self _)
  exact Sizes.accel ht.r_der.differentiableAt (ht.r_bound.trans (by norm_num))
    (ht.eventually.mono fun _ hs => hs.r_der.deriv) hp hh.1 hh.2

theorem r_der2 : DifferentiableAt ℝ (deriv r) F := ht.r_est.1
theorem r2_bound : |deriv (deriv r) F| ≤ 10^8 := ht.r_est.2

end Good
end
end PeakEarly
