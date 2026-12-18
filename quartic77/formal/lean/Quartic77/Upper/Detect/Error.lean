import Quartic77.Upper.Detect.Crude
import Quartic77.Upper.Detect.Exit

/-! An integrable error bound uniform over all branches of every exterior orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open MeasureTheory
variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ}

def cube (l : ChartLoop Γ) (j : Bool) := l.box (top j,-d) (dec 900000)
def error (l : ChartLoop Γ) (t : ℝ) :=
  dec 1000000*l.rate t+10^200000*(cube l true t+cube l false t)
theorem cerror (l : ChartLoop Γ) : Continuous (error l) :=
  (continuous_const.mul l.rate_c).add (continuous_const.mul ((l.box_c _ _).add (l.box_c _ _)))
theorem base_error (l : ChartLoop Γ) (t : ℝ) : dec 1000000*l.rate t ≤ error l t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (l.box_nn _ _ _) (l.box_nn _ _ _)))
theorem cube_error (l : ChartLoop Γ) (j : Bool) (t : ℝ) :
    10^200000*cube l j t ≤ error l t := by
  have hh : cube l j t ≤ cube l true t+cube l false t := by
    cases j
    · exact le_add_of_nonneg_left (l.box_nn _ _ _)
    · exact le_add_of_nonneg_right (l.box_nn _ _ _)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (le_add_of_nonneg_left (mul_nonneg (dec_pos _).le (l.rate_nn _)))

theorem small_error (l : ChartLoop Γ) : (∫ t in (0:ℝ)..l.T,error l t) ≤ dec 600000 := by
  have hr := l.rate_c.intervalIntegrable (μ:=volume) 0 l.T
  have hc (j : Bool) : IntervalIntegrable (cube l j) volume 0 l.T := (l.box_c _ _).intervalIntegrable _ _
  have hb (j : Bool) : (∫ t in (0:ℝ)..l.T,cube l j t) ≤ 96*dec 900000 :=
    l.box_length _ (dec_pos _)
  unfold error
  rw [intervalIntegral.integral_add (hr.const_mul _) (((hc true).add (hc false)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc true) (hc false)]
  refine (add_le_add (mul_le_mul_of_nonneg_left l.length (dec_pos _).le)
    (mul_le_mul_of_nonneg_left (add_le_add (hb true) (hb false)) (by positivity))).trans ?_
  have h₁ : (10:ℝ)^200000*dec 900000 ≤ dec 700000 := small (by decide)
  have h₂ : (10:ℝ)^3*dec 700000 ≤ dec 600000 := small (by decide)
  generalize (10:ℝ)^200000 = A at h₁ ⊢
  linarith only [h₁,h₂,dec_le (by decide : 700000 ≤ 1000000),dec_pos 700000]

theorem Route.wall_error (h : Route l F) (t : ℝ) (ht : |L (l.y t)| ≤ clip) :
    |pullW (l.x t) (l.y t) (l.V t).1 (l.V t).2-l.turn t| ≤ error l t :=
  (wall_match (h.point t) ht _ _).trans (base_error l t)

theorem Route.free_error (h : Route l F) (t : ℝ) {s : ℝ} (hs : |s|=1) (ht : s*|𝒰 l t|=𝒰 l t)
    (hc : ∀ j, active F j → 0 < sign j*l.x t → clip ≤ |L (l.y t)|) :
    |pullA F s (l.x t) (l.y t) (l.V t).1 (l.V t).2-l.turn t| ≤ error l t := by
  rcases le_or_gt clip |L (l.y t)| with he|he
  · exact (arc_match (h.point t) (h.below t) he hs ht (l.null t)).trans (base_error l t)
  obtain ⟨j,hj⟩ := (h.point t).side he.le
  have hq := (h.point t).quiet he.le hj (fun ha => he.not_ge (hc j ha hj))
  have hn : l.rate t ≤ cube l j t := by
    apply l.box_rate (dec_pos _)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    exact ⟨hq,by change |l.y t- -d| ≤ _;rw [sub_neg_eq_add];exact he.le.trans (dec_le (by decide))⟩
  exact ((h.point t).residual hs _ _).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans (cube_error l j t))

theorem Route.fence (h : Route l F) {v : ℝ → ℝ} (hc : ContinuousOn v (Icc 0 l.T))
    (he : ∀ t ∈ Ico 0 l.T,∃ a,HasDerivWithinAt v a (Ici t) t ∧ |a-l.turn t| ≤ error l t) :
    |v l.T-v 0| ≤ dec 600000 := by
  let z := fun t => v t-v 0-∫ u in (0:ℝ)..t,l.turn u
  let B := fun t => ∫ u in (0:ℝ)..t,error l u
  have ht (t : ℝ) := Low77.integral_der (l.turn_cont h.periodic) t
  have hb (t : ℝ) : HasDerivAt B (error l t) t := Low77.integral_der (cerror l) t
  have h₁ : ContinuousOn z (Icc 0 l.T) := (hc.sub continuousOn_const).sub
    (fun t _ => (ht t).continuousAt.continuousWithinAt)
  have ha (t : ℝ) (hs : t∈Ico 0 l.T) : ∃ D,HasDerivWithinAt z D (Ici t) t ∧ |D| ≤ error l t := by
    obtain ⟨a,hu,hv⟩ := he t hs
    exact ⟨_,(hu.sub_const _).sub (ht t).hasDerivWithinAt,hv⟩
  let w := fun t => if hs : t∈Ico 0 l.T then Classical.choose (ha t hs) else 0
  have hw (t : ℝ) (hs : t∈Ico 0 l.T) : HasDerivWithinAt z (w t) (Ici t) t ∧ |w t| ≤ error l t := by
    unfold w
    rw [dif_pos hs]
    exact Classical.choose_spec (ha t hs)
  have hg := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (B:=B) h₁ (fun t hs => (hw t hs).1)
    (by simp [z,B]) (fun t _ => (hb t).continuousAt.continuousWithinAt)
    (fun t _ => (hb t).hasDerivWithinAt) (fun t hs => (hw t hs).2) (right_mem_Icc.mpr l.pos.le)
  rw [Real.norm_eq_abs,show z l.T=v l.T-v 0 by unfold z;rw [l.turn_zero h.periodic,sub_zero]] at hg
  exact hg.trans (small_error l)
end Detect

end
end Quartic77.Upper
