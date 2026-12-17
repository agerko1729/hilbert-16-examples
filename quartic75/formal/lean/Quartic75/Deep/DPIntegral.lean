import Quartic75.Late.LLLeibniz
import Quartic75.Deep.DPArc
import Quartic75.Deep.DPContact

/-! # Second derivative of the level-arc integral in log tau -/

namespace DeepChord
open Set Filter MeasureTheory Function
open Cap75 (d1 d2)
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Good

variable {l s : ℝ}

private def lowerTip : ℝ → ℝ := -y false

private lemma lower_der : deriv lowerTip = -(deriv (y false)) := deriv.neg'

private lemma lower_der2 (ht : Good l) : DifferentiableAt ℝ (deriv lowerTip) l := by
  rw [lower_der]
  exact (ht.y_der2 false).neg

private lemma tip_smooth (ht : Good l) (i : Bool) : ContDiffAt ℝ 1 (y i) l :=
  LateChord.Leibniz.smooth_of_twice (ht.eventually.mono (fun _ hz => ⟨hz.y_der i,hz.y_der2 i⟩))

private lemma tip_order (ht : Good l) : lowerTip l ≤ y true l := by
  change -y false l ≤ _
  linarith only [ht.lower,ht.order]

private lemma inside_arc (ht : Good l) (hs : s ∈ Icc (lowerTip l) (y true l)) : Inside l s := by
  apply ht.inside
  exact abs_le.mpr ⟨(neg_le_neg ht.order.le).trans hs.1,hs.2⟩

private lemma regular (ht : Good l) : LateChord.Leibniz.Regular lowerTip (y true) F l :=
  ⟨(ht.tip_smooth false).neg,ht.tip_smooth true,ht.tip_order,
    fun _ hs => (ht.inside_arc hs).F_smooth.of_le (by norm_num)⟩

private lemma regular' (ht : Good l) : LateChord.Leibniz.Regular lowerTip (y true) (d1 F) l :=
  ⟨(ht.tip_smooth false).neg,ht.tip_smooth true,ht.tip_order,
    fun _ hs => Cap75.d1_smooth (ht.inside_arc hs).F_smooth⟩

theorem arc_der (ht : Good l) : DifferentiableAt ℝ arc l :=
  (LateChord.Leibniz.hasDerivAt (ht.eventually.mono (fun _ hz => hz.regular))).differentiableAt

private lemma arc_second (ht : Good l) :
    HasDerivAt (deriv arc) (LateChord.Leibniz.boundary (y true) F l - LateChord.Leibniz.boundary lowerTip F l +
      LateChord.Leibniz.integral lowerTip (y true) (d1 (d1 F)) l) l :=
  LateChord.Leibniz.second (ht.eventually.mono (fun _ hz => hz.regular))
    (ht.eventually.mono (fun _ hz => hz.regular')) ht.lower_der2 (ht.y_der2 true)

theorem arc_der2 (ht : Good l) : DifferentiableAt ℝ (deriv arc) l :=
  ht.arc_second.differentiableAt

/-- In the quadratic velocity term one velocity retains the endpoint factor `T`.
    The other is bounded uniformly. At a contact `T` equals the value of `K`. -/
private lemma boundary_bound {g : ℝ → ℝ} {T : ℝ}
    (hg : Inside l (g l)) (hs : 2/1000 ≤ |g l|) (he : J (g l)*T = tau l)
    (hd : |deriv g l| ≤ 100) (hw : |deriv g l| ≤ 10^6*T)
    (hd' : |deriv (deriv g) l| ≤ 10^14*T) :
    |LateChord.Leibniz.boundary g F l| ≤ 10^26 * tau l := by
  have ha := Wall.bm hd' hg.F_bound
  have hb := Wall.bm (Wall.bm (show |(2:ℝ)| ≤ 2 by norm_num) hd) hg.Fl_bound
  have hc := Wall.bm (Wall.bm hd hw) (hg.Fs_bound hs)
  unfold LateChord.Leibniz.boundary
  rw [pow_two]
  exact (Wall.ba (Wall.ba ha hb) hc).trans (by linarith only [he,tau_pos l])

private lemma interior_bound (ht : Good l) :
    |LateChord.Leibniz.integral lowerTip (y true) (d1 (d1 F)) l| ≤ 10^14 * tau l * 2 := by
  have hl : |y true l - lowerTip l| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.tip_order)]
    change y true l - (-y false l) ≤ 2
    linarith only [ht.order,ht.upper]
  have hs : uIoc (lowerTip l) (y true l) ⊆ Icc (lowerTip l) (y true l) := by
    rw [uIoc_of_le ht.tip_order]
    exact Ioc_subset_Icc_self
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := d1 (d1 F) l)
    (fun _ hz => (ht.inside_arc (hs hz)).Fll_bound)).trans
      (mul_le_mul_of_nonneg_left hl (mul_nonneg (by positivity) (tau_pos l).le))

theorem arc_bound (ht : Good l) : |deriv (deriv arc) l| ≤ 10^28 * tau l := by
  have hl : |LateChord.Leibniz.boundary lowerTip F l| ≤ 10^26 * tau l := by
    apply boundary_bound (T := K (x false l)) (ht.inside_arc ⟨le_rfl,ht.tip_order⟩)
    · change 2/1000 ≤ |-y false l|
      rw [abs_neg]
      exact ht.lower.le.trans (le_abs_self _)
    · change J (-y false l) * _ = _
      rw [show J (-y false l) = J (y false l) by simp only [J,neg_sq]]
      exact ht.JK false
    · rw [lower_der,Pi.neg_apply,abs_neg]
      exact ht.y_bound false
    · rw [lower_der,Pi.neg_apply,abs_neg]
      exact ht.yK_bound false
    · rw [lower_der,deriv.neg,abs_neg]
      exact ht.y2K_bound false
  have hr : |LateChord.Leibniz.boundary (y true) F l| ≤ 10^26 * tau l :=
    boundary_bound (ht.inside_arc ⟨ht.tip_order,le_rfl⟩)
      ((ht.lower.trans ht.order).le.trans (le_abs_self _)) (ht.JK true)
      (ht.y_bound true) (ht.yK_bound true) (ht.y2K_bound true)
  rw [ht.arc_second.deriv]
  exact (Wall.ba (Wall.bs hr hl) ht.interior_bound).trans (by linarith only [tau_pos l])

end Good

end
end DeepChord
