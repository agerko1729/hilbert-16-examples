import Quartic75.Medium.MCIntegralBase
import Quartic75.Medium.MCIntegralValue
import Quartic75.Medium.MCIntegrand
import Quartic75.Medium.MCWall

/-! # Derivative and slope variation of the chord test -/

namespace MidChord
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {b c : ℝ}

private lemma estimates : Moving.Bounds R :=
  ⟨fun hx hb => R_smooth hx hb,fun hx hb => R_bound hx hb,
    fun hx hb => Rx_bound hx hb,fun hx hb => Rb_bound hx hb,
    fun hx hb => Rbb_bound hx hb⟩

private def endpoint (t d b : ℝ) := d * R t b + Moving.J (Mid75.d2 R) t b

private lemma derivative (hb : b ∈ right) :
    HasDerivAt I (endpoint b 1 b - endpoint (A b) (deriv A b) b) b := by
  have hd := (Moving.endpoint estimates (hasDerivAt_id' b) (right_sub hb) hb).sub
    (Moving.endpoint estimates (a_der hb) (left_sub (av hb)) hb)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
  change I t = Moving.J R t t - Moving.J R (A t) t
  rw [value ht,Moving.split (R_cont ht) (right_sub ht) (left_sub (av ht))]

theorem ider (hb : b ∈ right) : DifferentiableAt ℝ I b :=
  (derivative hb).differentiableAt

/-- Leibniz rule including both endpoints. -/
theorem integral_deriv (hb : b ∈ right) :
    HasDerivAt I (R b b - deriv A b * R (A b) b + ∫ x in A b..b, deriv (R x) b) b := by
  apply (derivative hb).congr_deriv
  change _ = _ + ∫ x in A b..b, Mid75.d2 R x b
  rw [← Moving.split (Moving.dcont estimates hb) (right_sub hb) (left_sub (av hb))]
  unfold endpoint
  ring

theorem ilip (hb : b ∈ right) (hc : c ∈ right) :
    |deriv I b - deriv I c| ≤ 10^50 * |b-c| := by
  have h₁ : |endpoint b 1 b - endpoint c 1 c| ≤ 10^34 * |b-c| :=
    Moving.endpoint_error estimates hb hc (right_sub hb) (right_sub hc)
      (by norm_num) (by linarith only [abs_nonneg (b-c)]) (by rw [sub_self,abs_zero]; positivity)
  have h₂ : |endpoint (A b) (deriv A b) b - endpoint (A c) (deriv A c) c| ≤ 10^34 * |b-c| :=
    Moving.endpoint_error estimates hb hc (left_sub (av hb)) (left_sub (av hc))
      (a_slope hb) (a_dist hb hc) (a_lip hb hc)
  rw [(derivative hb).deriv,(derivative hc).deriv,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,h₂,abs_nonneg (b-c)]

end
end MidChord
