import Quartic75.Center.WCIntegralBase
import Quartic75.Center.WCIntegrand
import Quartic75.Center.WCWall

/-!
# Variation of the widest short-chord integral

We take the difference of two primitives at each contact. The
minus sign on the level term accounts for the reversed Q endpoints.
-/

namespace WideChord
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {b c x y d e : ℝ}

private lemma estimates : Moving.Bounds arc :=
  ⟨fun hz hb => arc_smooth hz hb,fun hz hb => arc_bound hz hb,
    fun hz hb => arcz_bound hz hb,fun hz hb => arcb_bound hz hb,
    fun hz hb => arcbb_bound hz hb⟩

private def W (x : ℝ) := ∫ t in 0..x, wall t
private def V (x b : ℝ) := W x - Moving.J arc (Q x) b

private def part (x d b : ℝ) :=
  d*wall x - ((-2*x*d)*arc (Q x) b + Moving.J (Mid75.d2 arc) (Q x) b)

private lemma origin : (0:ℝ) ∈ domain := by norm_num [domain]

private lemma wall_int (hx : x ∈ domain) (hy : y ∈ domain) :
    IntervalIntegrable wall volume x y :=
  (wall_cont.mono (ordConnected_Ioo.uIcc_subset hx hy)).intervalIntegrable

private lemma integral_eq (hb : b ∈ right) : I b = V b b - V (A b) b := by
  have ha := left_sub (av hb)
  have he : W (A b) + (∫ x in A b..b, wall x) = W b :=
    intervalIntegral.integral_add_adjacent_intervals (wall_int origin ha) (wall_int ha (right_sub hb))
  unfold I V
  rw [← Moving.split (arc_cont hb) (Q_left (av hb)) (Q_right hb),← he]
  ring

private lemma endpoint {g : ℝ → ℝ} (hg : HasDerivAt g d b) (hb : b ∈ right)
    (hx : g b ∈ domain) (hz : Q (g b) ∈ span) :
    HasDerivAt (fun t => V (g t) t) (part (g b) d b) b := by
  have hd : HasDerivAt W (wall (g b)) (g b) :=
    intervalIntegral.integral_hasDerivAt_right (wall_int origin hx)
      (wall_cont.stronglyMeasurableAtFilter isOpen_Ioo _ hx)
      (wall_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hq : HasDerivAt (fun t => Q (g t)) (-2*g b*d) b :=
    (Dyadic.ChordForm.wall_Q_deriv (g b)).comp b hg
  apply ((hd.comp b hg).sub (Moving.endpoint estimates hq hz hb)).congr_deriv
  unfold part
  rw [mul_comm (wall (g b)) d]

private lemma derivative (hb : b ∈ right) :
    HasDerivAt I (part b 1 b - part (A b) (deriv A b) b) b := by
  have h₁ := endpoint (hasDerivAt_id' b) hb (right_sub hb) (Q_right hb)
  have h₂ := endpoint (a_der hb) hb (left_sub (av hb)) (Q_left (av hb))
  apply (h₁.sub h₂).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hb] with t ht
  exact integral_eq ht

theorem ider (hb : b ∈ right) : DifferentiableAt ℝ I b :=
  (derivative hb).differentiableAt

theorem integral_deriv (hb : b ∈ right) :
    HasDerivAt I (wall b + 2*b*arc (Q b) b -
      deriv A b * (wall (A b) + 2*A b*arc (Q (A b)) b) +
      ∫ z in Q b..Q (A b), deriv (arc z) b) b := by
  apply (derivative hb).congr_deriv
  change _ = _ + ∫ z in Q b..Q (A b), Mid75.d2 arc z b
  rw [← Moving.split (Moving.dcont estimates hb) (Q_left (av hb)) (Q_right hb)]
  unfold part
  ring

private lemma twice_bound (hx : x ∈ domain) : |-2*x| ≤ 1 :=
  abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2])

private lemma part_error (hb : b ∈ right) (hc : c ∈ right)
    (hx : x ∈ domain) (hy : y ∈ domain) (hx' : Q x ∈ span) (hy' : Q y ∈ span)
    (hd : |d| ≤ 10) (hxy : |x-y| ≤ 10*|b-c|) (hde : |d-e| ≤ 10^8*|b-c|) :
    |part x d b - part y e c| ≤ 10^44*|b-c| := by
  have hw : |wall x - wall y| ≤ 10^32*|x-y| :=
    Moving.mvt (convex_Ioo _ _)
      (fun _ ht => (wall_smooth ht).differentiableAt (by norm_num)) (fun _ ht => wall_der_bound ht) hx hy
  have h₁ : |d * wall x - e * wall y| ≤ 10*|wall x - wall y| + |d-e| * 10^20 := by
    rw [show d * wall x - e * wall y = d * (wall x-wall y) + (d-e) * wall y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (wall_bound hy) (abs_nonneg _))
  have hd' : |-2*x*d| ≤ 10 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (twice_bound hx)).trans hd
  have hde' : |-2*x*d-(-2*y*e)| ≤ 10^10*|b-c| := by
    rw [show -2*x*d-(-2*y*e) = -2*(x-y)*d + (-2*y)*(d-e) by ring]
    calc
      _ ≤ |-2*(x-y)*d| + |(-2*y)*(d-e)| := abs_add_le _ _
      _ ≤ 2*|x-y| *10 + |d-e| := by
        rw [abs_mul,abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
          (mul_le_of_le_one_left (abs_nonneg _) (twice_bound hy))
      _ ≤ _ := by linarith only [hxy,hde,abs_nonneg (b-c)]
  have h₂ := Moving.endpoint_error estimates hb hc hx' hy' hd' ((Q_dist hx hy).trans hxy) hde'
  unfold part
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,h₂,hw,hde,hxy,abs_nonneg (b-c)]

theorem ilip (hb : b ∈ right) (hc : c ∈ right) :
    |deriv I b - deriv I c| ≤ 10^50 * |b-c| := by
  have h₁ : |part b 1 b - part c 1 c| ≤ 10^44*|b-c| :=
    part_error hb hc (right_sub hb) (right_sub hc) (Q_right hb) (Q_right hc)
      (by norm_num) (by linarith only [abs_nonneg (b-c)]) (by rw [sub_self,abs_zero]; positivity)
  have h₂ := part_error hb hc (left_sub (av hb)) (left_sub (av hc)) (Q_left (av hb)) (Q_left (av hc))
    (a_slope hb) (a_dist hb hc) (a_lip hb hc)
  rw [(derivative hb).deriv,(derivative hc).deriv,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,h₂,abs_nonneg (b-c)]

end
end WideChord
