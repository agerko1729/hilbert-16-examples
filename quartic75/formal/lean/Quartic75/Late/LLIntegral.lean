import Quartic75.Late.LLLeibniz
import Quartic75.Late.LLArc
import Quartic75.Late.LLGeometry
import Quartic75.Late.LLContact

/-! # Second derivative of the level-arc integral in log tau -/

namespace LateChord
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
  Leibniz.smooth_of_twice (ht.eventually.mono (fun _ hz => ⟨hz.y_der i,hz.y_der2 i⟩))

private lemma tip_order (ht : Good l) : lowerTip l ≤ y true l := by
  change -y false l ≤ _
  linarith only [ht.lower,ht.order]

private lemma inside_arc (ht : Good l) (hs : s ∈ Icc (lowerTip l) (y true l)) : Inside l s := by
  apply ht.inside
  exact abs_le.mpr ⟨(neg_le_neg ht.order.le).trans hs.1,hs.2⟩

private lemma regular (ht : Good l) : Leibniz.Regular lowerTip (y true) F l :=
  ⟨(ht.tip_smooth false).neg,ht.tip_smooth true,ht.tip_order,
    fun _ hs => (ht.inside_arc hs).F_smooth.of_le (by norm_num)⟩

private lemma regular' (ht : Good l) : Leibniz.Regular lowerTip (y true) (d1 F) l :=
  ⟨(ht.tip_smooth false).neg,ht.tip_smooth true,ht.tip_order,
    fun _ hs => Cap75.d1_smooth (ht.inside_arc hs).F_smooth⟩

theorem arc_der (ht : Good l) : DifferentiableAt ℝ arc l :=
  (Leibniz.hasDerivAt (ht.eventually.mono (fun _ hz => hz.regular))).differentiableAt

private lemma arc_second (ht : Good l) :
    HasDerivAt (deriv arc) (Leibniz.boundary (y true) F l - Leibniz.boundary lowerTip F l +
      Leibniz.integral lowerTip (y true) (d1 (d1 F)) l) l :=
  Leibniz.second (ht.eventually.mono (fun _ hz => hz.regular))
    (ht.eventually.mono (fun _ hz => hz.regular')) ht.lower_der2 (ht.y_der2 true)

theorem arc_der2 (ht : Good l) : DifferentiableAt ℝ (deriv arc) l :=
  ht.arc_second.differentiableAt

private lemma boundary_bound {g : ℝ → ℝ} (hg : Inside l (g l)) (hs : 2/1000 ≤ |g l|)
    (hd : |deriv g l| ≤ 100) (hd' : |deriv (deriv g) l| ≤ 10^8) :
    |Leibniz.boundary g F l| ≤ 10^18 := by
  unfold Leibniz.boundary
  calc
    _ ≤ |deriv (deriv g) l * F l (g l)| + |2*deriv g l * d1 F l (g l)| +
        |(deriv g l)^2 * d2 F l (g l)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (10:ℝ)^8*10^9 + 2*100*10^9 + 100^2*10^12 := by
      have h₁ := hg.F_bound
      have h₂ := hg.Fl_bound
      have h₃ := hg.Fs_bound hs
      simp only [abs_mul,abs_pow,abs_two]
      gcongr
    _ ≤ _ := by norm_num

private lemma interior_bound (ht : Good l) :
    |Leibniz.integral lowerTip (y true) (d1 (d1 F)) l| ≤ 10^9 := by
  have hl : |y true l - lowerTip l| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.tip_order)]
    change y true l - (-y false l) ≤ 1
    linarith only [ht.order,ht.upper]
  have hs : uIoc (lowerTip l) (y true l) ⊆ Icc (lowerTip l) (y true l) := by
    rw [uIoc_of_le ht.tip_order]
    exact Ioc_subset_Icc_self
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := d1 (d1 F) l)
    (fun _ hz => (ht.inside_arc (hs hz)).Fll_bound)).trans (mul_le_of_le_one_right (by positivity) hl)

theorem arc_bound (ht : Good l) : |deriv (deriv arc) l| ≤ 10^19 := by
  have hl : |Leibniz.boundary lowerTip F l| ≤ 10^18 := by
    apply boundary_bound (ht.inside_arc ⟨le_rfl,ht.tip_order⟩)
    · change 2/1000 ≤ |-y false l|
      rw [abs_neg]
      exact ht.lower.le.trans (le_abs_self _)
    · rw [lower_der,Pi.neg_apply,abs_neg]
      exact ht.y_bound false
    · rw [lower_der,deriv.neg,abs_neg]
      exact ht.y2_bound false
  have hr : |Leibniz.boundary (y true) F l| ≤ 10^18 :=
    boundary_bound (ht.inside_arc ⟨ht.tip_order,le_rfl⟩)
      ((ht.lower.trans ht.order).le.trans (le_abs_self _)) (ht.y_bound true) (ht.y2_bound true)
  rw [ht.arc_second.deriv]
  calc
    _ ≤ |Leibniz.boundary (y true) F l| + |Leibniz.boundary lowerTip F l| +
        |Leibniz.integral lowerTip (y true) (d1 (d1 F)) l| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (10:ℝ)^18 + 10^18 + 10^9 := add_le_add (add_le_add hr hl) ht.interior_bound
    _ ≤ _ := by norm_num

end Good

end
end LateChord
