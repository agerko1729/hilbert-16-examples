import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
The implicit stretched coordinate is obtained by inverting exp(z) + z.
The nominal coordinate joins the cubic smoothly to zero.
-/
namespace Cap75.Wall
noncomputable section
open Filter Set
open scoped Topology

private def f (z : ℝ) := Real.exp z + z

private lemma mono : StrictMono f :=
  fun _ _ h => add_lt_add (Real.exp_lt_exp.mpr h) h

private lemma onto : Function.Surjective f := by
  intro x
  apply intermediate_value_univ (min 0 (x-1)) x (show Continuous f by unfold f; fun_prop)
  have h : Real.exp (min 0 (x-1)) ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
  constructor
  · unfold f
    linarith [min_le_right 0 (x-1)]
  · unfold f
    linarith [Real.exp_pos x]

private def iso : ℝ ≃o ℝ := mono.orderIsoOfSurjective f onto

private lemma back (x : ℝ) : f (iso.symm x) = x := iso.apply_symm_apply x

private lemma iso_D (x : ℝ) :
    HasDerivAt iso.symm (Real.exp (iso.symm x) + 1)⁻¹ x :=
  HasDerivAt.of_local_left_inverse iso.symm.continuous.continuousAt
    ((Real.hasDerivAt_exp _).add (hasDerivAt_id _))
    (by positivity) (Eventually.of_forall back)

def actual (e Y : ℝ) : ℝ := e * Real.exp (iso.symm (Y^3/e + Y))

theorem actual_pos {e : ℝ} (he : 0 < e) (Y : ℝ) : 0 < actual e Y := by
  unfold actual
  positivity

theorem actual_eq {e : ℝ} (he : 0 < e) (Y : ℝ) :
    actual e Y + e * Real.log (actual e Y / e) = Y^3 + e*Y := by
  rw [actual, mul_div_cancel_left₀ _ he.ne', Real.log_exp, ← mul_add]
  change e * f (iso.symm (Y^3/e + Y)) = _
  rw [back]
  field_simp

def first (e Y : ℝ) := (3*Y^2+e) * (actual e Y / (actual e Y + e))
def second (e Y : ℝ) :=
  6*Y * (actual e Y / (actual e Y + e)) +
    (3*Y^2+e)^2 * (actual e Y * e / (actual e Y + e)^3)

theorem actual_D {e : ℝ} (he : 0 < e) (Y : ℝ) :
    HasDerivAt (actual e) (first e Y) Y := by
  have h := (((iso_D (Y^3/e+Y)).comp (h := fun x : ℝ => x^3/e+x) Y
    (((hasDerivAt_pow 3 Y).div_const e).add (hasDerivAt_id Y))).exp).const_mul e
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Nat.reduceSub, Nat.cast_ofNat,
    first, actual]
  field_simp

theorem first_D {e : ℝ} (he : 0 < e) (Y : ℝ) :
    HasDerivAt (first e) (second e Y) Y := by
  have ht := actual_pos he Y
  have h := actual_D he Y
  have hd := (((hasDerivAt_pow 2 Y).const_mul 3).add_const e).mul
    (h.div (h.add_const e) (by positivity))
  refine hd.congr_deriv ?_
  simp only [Pi.div_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, first, second]
  field_simp
  ring

private theorem twice {u v w : ℝ → ℝ} (h : ∀ Y, HasDerivAt u (v Y) Y)
    (h' : ∀ Y, HasDerivAt v (w Y) Y) (hc : Continuous w) : ContDiff ℝ 2 u := by
  have e : deriv u = v := funext fun Y => (h Y).deriv
  have e' : deriv v = w := funext fun Y => (h' Y).deriv
  apply (contDiff_succ_iff_deriv (n := 1)).2
  refine ⟨fun Y => (h Y).differentiableAt, by simp, ?_⟩
  rw [e, contDiff_one_iff_deriv, e']
  exact ⟨fun Y => (h' Y).differentiableAt, hc⟩

theorem actual_smooth {e : ℝ} (he : 0 < e) : ContDiff ℝ 2 (actual e) := by
  apply twice (actual_D he) (first_D he)
  have hc : Continuous (actual e) := continuous_iff_continuousAt.2 fun Y =>
    (actual_D he Y).continuousAt
  have hn (Y : ℝ) := (add_pos (actual_pos he Y) he).ne'
  unfold second
  fun_prop (disch := aesop)

def nominal (Y : ℝ) := (max Y 0)^3

private lemma positive_part_pow (k : ℕ) (hk : 2 ≤ k) (Y : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^k) ((k:ℝ) * (max Y 0)^(k-1)) Y := by
  have hk₀ : k ≠ 0 := by omega
  have hk₁ : k-1 ≠ 0 := by omega
  rcases lt_trichotomy Y 0 with h | rfl | h
  · rw [max_eq_right h.le, zero_pow hk₁, mul_zero]
    apply (hasDerivAt_const Y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with x hx
    simp [max_eq_right hx.le, hk₀]
  · rw [max_self, zero_pow hk₁, mul_zero]
    have hp : HasDerivWithinAt (fun x : ℝ => (max x 0)^k) 0 (Ici 0) 0 := by
      have hh := (hasDerivAt_pow k (0:ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow hk₁, mul_zero] at hh
      exact hh.congr_of_mem (fun x hx => by simp only [max_eq_left (mem_Ici.mp hx)]) (by simp)
    have hm : HasDerivWithinAt (fun x : ℝ => (max x 0)^k) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (by simp)
      intro x hx
      simp [max_eq_right (mem_Iic.mp hx), hk₀]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hm.union hp
  · rw [max_eq_left h.le]
    apply (hasDerivAt_pow k Y).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with x hx
    simp only [max_eq_left hx.le]

theorem nominal_D (Y : ℝ) : HasDerivAt nominal (3*(max Y 0)^2) Y :=
  positive_part_pow 3 (by decide) Y

theorem nominal_DD (Y : ℝ) : HasDerivAt (fun x => 3*(max x 0)^2) (6*max Y 0) Y := by
  refine ((positive_part_pow 2 (by decide) Y).const_mul 3).congr_deriv ?_
  norm_num
  ring

theorem nominal_smooth : ContDiff ℝ 2 nominal :=
  twice nominal_D nominal_DD (by fun_prop)

end
end Cap75.Wall
