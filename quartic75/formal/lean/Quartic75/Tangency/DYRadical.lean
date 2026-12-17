import Quartic75.Tangency.DYMoment
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Uniform expansion of the radical on the short chord

The proof keeps the ratio parameter bounded while the height tends to zero.
It applies the analytic binomial expansion to the small square-root argument
and then the exponential expansion to a finite sum.
-/

namespace ChordFormula.Radical
open Asymptotics Filter Finset
open scoped Topology
noncomputable section

def coeff (ρ : ℝ) (j : ℕ) :=
  (∑ l ∈ Finset.range (j+1), Ring.choose (1/2:ℝ) l * (gamma j l:ℝ) * ρ^l) /
    (j.factorial:ℝ)

/-- The same coefficient expressed with the integer recurrence in DYFormula. -/
theorem coeff_eq (ρ : ℝ) (j : ℕ) :
    coeff ρ j =
    (∑ l ∈ range (j+1), (halfBinom l:ℝ) / 4^l * (gamma j l:ℝ) * ρ^l) /
      (j.factorial:ℝ) := by
  simp [coeff, halfBinom_cast]

@[simp] theorem coeff_zero (ρ : ℝ) : coeff ρ 0 = 1 := by
  simp [coeff, gamma]

theorem gamma_zero {j l : ℕ} (h : j < l) : gamma j l = 0 := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) (-1)
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, mul_one, Pi.zero_apply] at e
  suffices hz : (gamma j l:ℝ) = 0 by exact_mod_cast hz
  rw [gamma_cast]
  calc
    _ = (-1:ℝ)^j * (∑ r ∈ range (l+1),
      (-1:ℝ)^(l-r) * l.choose r * (-1+(r:ℝ))^j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [show 1-(r:ℝ)=(-1)*(-1+r) by ring, mul_pow]
        ring
    _ = 0 := by rw [e, mul_zero]

private theorem sqrt_expansion (n : ℕ) :
    (fun t : ℝ => Real.sqrt (1+t) - ∑ l ∈ range n, Ring.choose (1/2:ℝ) l * t^l)
      =O[𝓝 0] (fun t => t^n) := by
  have e := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1/2:ℝ))).isBigO_sub_partialSum_pow n
  apply IsBigO.of_norm_right
  simpa [FormalMultilinearSeries.partialSum, binomialSeries, Real.sqrt_eq_rpow,
    norm_pow, mul_comm] using e

private def weight (l r : ℕ) : ℝ := (-1:ℝ)^(l-r) * l.choose r

private theorem exp_combination (l : ℕ) (h : ℝ) :
    Real.exp h * (Real.exp (-h)-1)^l =
    ∑ r ∈ range (l+1), weight l r * Real.exp ((1-(r:ℝ))*h) := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (1-(r:ℝ))*h = h+(r:ℝ)*(-h) by ring, Real.exp_add, Real.exp_nat_mul]
  unfold weight
  ring

private theorem exp_trunc (l n : ℕ) (h : ℝ) :
    ∑ r ∈ range (l+1), weight l r *
      (∑ j ∈ range n, ((1-(r:ℝ))*h)^j / j.factorial) =
    ∑ j ∈ range n, (gamma j l:ℝ) * (h^j / j.factorial) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [gamma_cast, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_pow]
  unfold weight
  ring

private theorem coeff_trunc (ρ h : ℝ) (n : ℕ) :
    ∑ l ∈ range n, Ring.choose (1/2:ℝ) l * ρ^l *
      (∑ j ∈ range n, (gamma j l:ℝ) * (h^j / j.factorial)) =
    ∑ j ∈ range n, coeff ρ j * h^j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
  unfold coeff
  rw [Finset.sum_div, Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono hj')]
  · apply Finset.sum_congr rfl
    intro l _
    ring
  · intro l _ hl
    have : j < l := by simpa using hl
    simp [gamma_zero this]

variable {α : Type*} {f : Filter α} {ρ h : α → ℝ}

private theorem exp_approx (hh : Tendsto h f (𝓝 0)) (a : ℝ) (n : ℕ) :
    (fun x => Real.exp (a*h x) - ∑ j ∈ range n, (a*h x)^j / j.factorial)
      =O[f] (fun x => (h x)^n) := by
  have ha : Tendsto (fun x => a*h x) f (𝓝 0) := by simpa using hh.const_mul a
  exact ((Real.exp_sub_sum_range_isBigO_pow n).comp_tendsto ha).trans
    ((isBigO_const_mul_self a h f).pow n)

private theorem power_approx (hh : Tendsto h f (𝓝 0)) (l n : ℕ) :
    (fun x => Real.exp (h x)*(Real.exp (-h x)-1)^l -
      ∑ j ∈ range n, (gamma j l:ℝ) * ((h x)^j / j.factorial))
      =O[f] (fun x => (h x)^n) := by
  have e := IsBigO.sum (fun r (_ : r ∈ range (l+1)) =>
    (exp_approx hh (1-(r:ℝ)) n).const_mul_left (weight l r))
  simpa only [mul_sub, Finset.sum_sub_distrib, ← exp_combination, exp_trunc] using e

/-- The ratio may vary along an arbitrary filter. Boundedness suffices. -/
theorem expansion (hr : ρ =O[f] (fun _ => (1:ℝ))) (hh : Tendsto h f (𝓝 0)) (n : ℕ) :
    (fun x => Real.exp (h x) * Real.sqrt (1 + ρ x*(Real.exp (-h x)-1)) -
      ∑ j ∈ range n, coeff (ρ x) j * (h x)^j) =O[f] (fun x => (h x)^n) := by
  let t := fun x => ρ x * (Real.exp (-h x)-1)
  have hsub : (fun x => Real.exp (-h x)-1) =O[f] h := by
    simpa using exp_approx hh (-1) 1
  have ht : t =O[f] h := by simpa only [one_mul] using hr.mul hsub
  have hx : (fun x => Real.exp (h x)) =O[f] (fun _ => (1:ℝ)) :=
    ((Real.continuous_exp.tendsto 0).comp hh).isBigO_one ℝ
  have h₁ := hx.mul
    (((sqrt_expansion n).comp_tendsto (ht.trans_tendsto hh)).trans (ht.pow n))
  let Q := fun x => ∑ l ∈ range n, Ring.choose (1/2:ℝ) l * (ρ x)^l *
    (Real.exp (h x) * (Real.exp (-h x)-1)^l)
  have hid (x : α) : Real.exp (h x) *
      (∑ l ∈ range n, Ring.choose (1/2:ℝ) l * (t x)^l) = Q x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [t]
    rw [mul_pow]
    ring
  have h₂ : (fun x => Real.exp (h x)*Real.sqrt (1+t x) - Q x)
      =O[f] (fun x => (h x)^n) := by
    simpa only [Function.comp_apply, mul_sub, hid, one_mul] using h₁
  have hp (l : ℕ) : (fun x => Ring.choose (1/2:ℝ) l * (ρ x)^l *
     (Real.exp (h x) * (Real.exp (-h x)-1)^l -
       ∑ j ∈ range n, (gamma j l:ℝ)*((h x)^j / j.factorial)))
      =O[f] (fun x => (h x)^n) := by
    simpa only [one_pow, one_mul] using
      ((hr.pow l).const_mul_left (Ring.choose (1/2:ℝ) l)).mul (power_approx hh l n)
  have h₃ : (fun x => Q x - ∑ j ∈ range n, coeff (ρ x) j * (h x)^j)
      =O[f] (fun x => (h x)^n) := by
    simpa only [mul_sub, Finset.sum_sub_distrib, coeff_trunc] using
      IsBigO.sum (fun l (_ : l ∈ range n) => hp l)
  simpa only [sub_add_sub_cancel] using h₂.add h₃

/-- A single radius and bound work for every ratio in the given range. -/
theorem uniform_order (R : ℝ) (n : ℕ) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ ρ h : ℝ, |ρ| ≤ R → |h| < δ →
      |Real.exp h * Real.sqrt (1 + ρ*(Real.exp (-h)-1)) -
        ∑ j ∈ range n, coeff ρ j * h^j| ≤ C * |h|^n := by
  let A := {r : ℝ // |r| ≤ R} × ℝ
  let r : A → ℝ := fun x => x.1.val
  let y : A → ℝ := fun x => x.2
  let l := comap y (𝓝 0)
  have hy : Tendsto y l (𝓝 0) := tendsto_comap
  have hr : r =O[l] (fun _ => (1:ℝ)) := by
    refine IsBigO.of_bound R (Eventually.of_forall fun x => ?_)
    simpa only [norm_one, mul_one, Real.norm_eq_abs] using x.1.property
  obtain ⟨C, hc, hb⟩ := (expansion hr hy n).exists_pos
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp hb.bound)
  refine ⟨C, hc, δ, hδ, ?_⟩
  intro ρ h hρ hh
  have hd : dist h (0:ℝ) < δ := by simpa using hh
  simpa only [r, y, Real.norm_eq_abs, abs_pow] using he hd (⟨ρ, hρ⟩, h) rfl

theorem uniform (R : ℝ) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ ρ h : ℝ, |ρ| ≤ R → |h| < δ →
      |Real.exp h * Real.sqrt (1 + ρ*(Real.exp (-h)-1)) -
        ∑ j ∈ range 13, coeff ρ j * h^j| ≤ C * |h|^13 :=
  uniform_order R 13


end
end ChordFormula.Radical
