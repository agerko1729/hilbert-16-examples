import Quartic75.Tangency.DYResult
import Quartic75.ExteriorAssemble
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Value and derivative tails for the short chord

The odd expansion needs to represent the chord test only for positive
arguments. In fact the function v ↦ V(T - v²) is even on the full real
line. Its continuation from the positive half can be odd.

The identification of the twelve coefficients with the algebraic
expressions in DYJets and the Cauchy estimates are proved in DYCertified.
Termwise differentiation and both normalized bounds follow here.
-/
namespace Dyadic.Series

noncomputable section
open Quartic75 Filter Set
open scoped Topology
set_option autoImplicit false

local notation "a" => Cheb.ordinary

def degree (n : ℕ) : ℕ := 2*n + 3

def term (c : ℕ → ℝ) (n : ℕ) (v : ℝ) := c (degree n) * v ^ degree n

def slope (c : ℕ → ℝ) (n : ℕ) (v : ℝ) :=
  (degree n : ℝ) * c (degree n) * v ^ (2*n + 2)

/-- The coefficient index is the degree. The values at even indices
and at index one are unused. -/
structure Expansion (G : ℝ → ℝ) (c : ℕ → ℝ) : Prop where
  first : ∀ n < 12, c (degree n) = Result.raw (degree n)
  cauchy : ∀ n, 12 ≤ n → |c (degree n)| ≤ 16000^degree n
  sum : ∀ v ∈ Ioo 0 (6*a), HasSum (fun n => term c n v) (G v)

variable {G : ℝ → ℝ} {c : ℕ → ℝ}

private lemma apos : 0 < a := by linarith only [Cheb.ordinary_bounds.1]

private def major (c : ℕ → ℝ) (n : ℕ) :=
  (degree n : ℝ) * |c (degree n)| * (6*a)^(2*n)

private def high (n : ℕ) :=
  (degree n : ℝ) * 16000^3 * (96000*a)^(2*n)

private lemma major_nonneg (n : ℕ) : 0 ≤ major c n := by
  have ha := apos
  unfold major
  positivity

private lemma major_high (h : Expansion G c) (n : ℕ) (hn : 12 ≤ n) :
    major c n ≤ high n := by
  have ha := apos
  unfold major high
  calc
    _ ≤ (degree n : ℝ) * 16000^degree n * (6*a)^(2*n) := by
      gcongr
      exact h.cauchy n hn
    _ = _ := by
      rw [show degree n = 2*n + 3 from rfl, pow_add,
        show 96000*a = 16000*(6*a) by ring, mul_pow (16000 : ℝ)]
      ring

private lemma high_step (n : ℕ) : high (n+1) ≤ high n * (1/2) := by
  have ha := apos
  have hu : 96000*a ≤ (1/2 : ℝ) := by linarith only [Cheb.ordinary_bounds.2]
  have hk : (degree (n+1) : ℝ) ≤ 2 * (degree n : ℝ) := by
    exact_mod_cast (show degree (n+1) ≤ 2*degree n by unfold degree; omega)
  unfold high
  rw [show 2*(n+1)=2*n+2 by omega, pow_add]
  calc
    _ ≤ (2*(degree n : ℝ)) * 16000^3 * ((96000*a)^(2*n) * (1/2)^2) := by gcongr
    _ = _ := by ring

private lemma high_geometric (n : ℕ) : high (n+12) ≤ high 12 * (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+12=n+12+1 by omega, pow_succ, ← _root_.mul_assoc]
    exact (high_step _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

private lemma major_far (h : Expansion G c) (n : ℕ) :
    ‖major c (n+12)‖ ≤ high 12 * (1/2)^n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (major_nonneg _)]
  exact (major_high h _ (by omega)).trans (high_geometric n)

private lemma major_sum (h : Expansion G c) : Summable (major c) :=
  (summable_nat_add_iff 12).mp
    ((hasSum_geometric_two.mul_left (high 12)).summable.of_norm_bounded (major_far h))

private lemma term_deriv (n : ℕ) (v : ℝ) : HasDerivAt (term c n) (slope c n v) v := by
  have hd := (hasDerivAt_pow (degree n) v).const_mul (c (degree n))
  rw [show degree n - 1 = 2*n+2 by unfold degree; omega] at hd
  unfold term slope
  convert hd using 1
  ring

private lemma slope_bound (n : ℕ) (v : ℝ) (hv : v ∈ Ioo 0 (6*a)) :
    ‖slope c n v‖ ≤ (6*a)^2 * major c n := by
  have ha := apos
  have hp := hv.1
  unfold slope major
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg hp.le _)]
  calc
    _ ≤ (degree n : ℝ) * |c (degree n)| * (6*a)^(2*n+2) := by gcongr; exact hv.2.le
    _ = _ := by rw [pow_add]; ring

/-- Differentiate the expansion locally, using a uniform summable
bound on the termwise derivatives throughout the open interval. -/
theorem Expansion.deriv_sum (h : Expansion G c) {v : ℝ} (hv : v ∈ Ioo 0 (6*a)) :
    DifferentiableAt ℝ G v ∧ HasSum (fun n => slope c n v) (deriv G v) := by
  have hs := (major_sum h).mul_left ((6*a)^2)
  have hd := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_deriv (c := c) n y) (slope_bound (c := c)) hv (h.sum v hv).summable hv
  have he : G =ᶠ[𝓝 v] (fun x => ∑' n, term c n x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with x hx
    exact (h.sum x hx).tsum_eq.symm
  have hg := hd.congr_of_eventuallyEq he
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.deriv]
  exact (hs.of_norm_bounded (fun n => slope_bound n v hv)).hasSum

private def scale : ℝ := 10^386

private def weight (b : Bool) (n : ℕ) : ℝ :=
  if b then degree n else 1

private def normalized (c : ℕ → ℝ) (b : Bool) (u : ℝ) (n : ℕ) :=
  weight b n * (scale * a ^ degree n * c (degree n)) * u ^ (2*n)

private lemma eval_mem {u : ℝ} (hu : u ∈ Ioo 0 6) : a*u ∈ Ioo 0 (6*a) := by
  rw [_root_.mul_comm 6]
  exact ⟨mul_pos apos hu.1, mul_lt_mul_of_pos_left hu.2 apos⟩

private lemma normalized_sum (h : Expansion G c) {u : ℝ} (hu : u ∈ Ioo 0 6) :
    HasSum (normalized c false u) (scale * G (a*u) / u^3) ∧
    HasSum (normalized c true u) (scale * a * deriv G (a*u) / u^2) := by
  have hv := eval_mem hu
  have hs := h.sum (a*u) hv
  have hd := (h.deriv_sum hv).2
  constructor
  · apply ((hs.mul_left scale).div_const _).congr_fun
    intro n
    apply (eq_div_iff (pow_ne_zero _ hu.1.ne')).mpr
    simp only [normalized, weight, Bool.false_eq_true, ↓reduceIte, term, degree,
      mul_pow, pow_add]
    ring
  · apply ((hd.mul_left (scale*a)).div_const _).congr_fun
    intro n
    apply (eq_div_iff (pow_ne_zero _ hu.1.ne')).mpr
    simp only [normalized, weight, ↓reduceIte, slope, degree, mul_pow, pow_add]
    ring

private lemma normalized_bound (n : ℕ) (b : Bool) {u : ℝ} (hu : u ∈ Ioo 0 6) :
    ‖normalized c b u n‖ ≤ (scale*a^3) * major c n := by
  have hp := apos
  have hs : 0 < scale := by unfold scale; positivity
  have h₀ : 0 ≤ weight b n := by unfold weight; split <;> positivity
  have hw : weight b n ≤ degree n := by
    unfold weight
    split
    · exact le_rfl
    · exact_mod_cast (show 1 ≤ degree n from by unfold degree; omega)
  have hpos := hu.1
  unfold normalized
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h₀,
    abs_of_nonneg (by positivity : 0 ≤ scale * a ^ degree n),
    abs_of_nonneg (pow_nonneg hpos.le _)]
  calc
    _ ≤ (degree n : ℝ) * (scale * a ^ degree n * |c (degree n)|) * 6 ^ (2*n) := by
      have hb : 0 ≤ scale * a ^ degree n * |c (degree n)| :=
        mul_nonneg (mul_nonneg hs.le (pow_nonneg hp.le _)) (abs_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hw hb)
        (pow_le_pow_left₀ hu.1.le hu.2.le _) (pow_nonneg hpos.le _)
        (mul_nonneg (Nat.cast_nonneg _) hb)
    _ = _ := by unfold major degree; rw [pow_add, mul_pow]; ring

private lemma normalized_polynomial (h : Expansion G c) (b : Bool) (u : ℝ) :
    ∑ n ∈ Finset.range 8, normalized c b u n = ChordSigns.test Result.table b u := by
  rw [← Fin.sum_univ_eq_sum_range, ChordSigns.test, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  have hm : weight b i.val = (ChordSigns.mult b i : ℝ) := by
    cases b <;> simp [weight, ChordSigns.mult, degree]
  unfold normalized
  rw [hm, h.first _ (show i.val < 12 by omega)]
  rfl

private lemma major_exact (h : Expansion G c) (n : ℕ) (hn : n < 12) :
    (scale*a^3)*major c n = (degree n : ℝ) * 6^(2*n) * |Result.d (degree n)| := by
  have hp := apos
  have hs : 0 < scale := by unfold scale; positivity
  unfold major
  rw [h.first n hn]
  change _ = _ * |scale * a^degree n * Result.raw (degree n)|
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ scale * a^degree n)]
  rw [show degree n = 2*n + 3 from rfl, pow_add, mul_pow]
  ring

private lemma far_bound (h : Expansion G c) :
    ∑' n, (scale*a^3)*major c (n+12) ≤ 54 * scale * (96000*a)^27 := by
  have hp := apos
  have hs : 0 < scale := by unfold scale; positivity
  have hb := ((summable_nat_add_iff 12).mpr (major_sum h)).hasSum
  have hj := hb.norm_le_of_bounded (hasSum_geometric_two.mul_left (high 12)) (major_far h)
  rw [Real.norm_eq_abs] at hj
  rw [tsum_mul_left]
  calc
    _ ≤ (scale*a^3)*(high 12 * 2) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj) (by positivity)
    _ = 54 * scale * (96000*a)^27 / 216 := by
      unfold high degree
      norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
      ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

private lemma remainder (h : Expansion G c) (b : Bool) {u y : ℝ}
    (hu : u ∈ Ioo 0 6) (hy : HasSum (normalized c b u) y) :
    |y - ChordSigns.test Result.table b u| ≤ Result.tailBound + 54 * scale * (96000*a)^27 := by
  have hv := (hasSum_nat_add_iff' 8).mpr hy
  rw [normalized_polynomial h b u] at hv
  have hb := ((summable_nat_add_iff 8).mpr (major_sum h)).mul_left (scale*a^3)
  have hh := hv.norm_le_of_bounded hb.hasSum (fun n => normalized_bound _ b hu)
  rw [Real.norm_eq_abs, ← hb.sum_add_tsum_nat_add 4] at hh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.add_assoc] at hh
  rw [major_exact h 8 (by decide), major_exact h 9 (by decide),
    major_exact h 10 (by decide), major_exact h 11 (by decide)] at hh
  simp only [degree, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hh
  refine (hh.trans (add_le_add_right (far_bound h) _)).trans ?_
  apply add_le_add_left
  unfold Result.tailBound
  apply le_add_of_nonneg_right
  have hp : 0 < (Quartic75.Data.ordinaryScale : ℝ) := apos
  positivity

private lemma tighter_sound {b : Box} (x : V b) (hn : 10^18 * b.hi < S)
    (t : ℝ) (ht : Within xiBox t) : x.val t < 1 / 10^18 := by
  have h := (x.ok t ht).2
  have u : 10^18 * (b.hi:ℝ) < (S:ℝ) := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ S_pos.le
  linarith

open Jets Contact Result in
private lemma tighter_tail : Result.tailBound < 1 / 10^18 := by
  have h := tighter_sound Jets.tailExpr (by decide +kernel) xi xi_within
  change (↑(53601088241664:ℕ):ℝ) * |d19.val xi| +
    (↑(2132759090036736:ℕ):ℝ) * |d21.val xi| +
    (↑(84091644121448448:ℕ):ℝ) * |d23.val xi| +
    (↑(3290542596056678400:ℕ):ℝ) * |d25.val xi| +
    (↑(54:ℕ):ℝ) * ((↑(10^386:ℕ):ℝ) *
      ((↑(2000:ℕ):ℝ) * (Quartic75.Data.ordinaryScale:ℝ))^27) < _ at h
  rw [scale19,scale21,scale23,scale25,Nat.cast_pow] at h
  unfold tailBound
  rw [_root_.mul_assoc (54:ℝ)]
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h

/-- Reuse the dyadic enclosure for degrees 19 to 25, including its
nonnegative surplus, then add the full bound from degree 27 on. -/
private lemma total_tail : Result.tailBound + 54 * scale * (96000*a)^27 < 1 / 10^17 := by
  have hp := apos
  have hu := Cheb.ordinary_bounds.2.le
  have hf : 54 * scale * (96000*a)^27 ≤ 1 / 10^18 := by
    unfold scale
    calc
      _ ≤ (54 : ℝ) * 10^386 * (96000 * (28 / 10^23))^27 := by gcongr
      _ ≤ _ := by
        rw [show 386 = 193+193 by decide, pow_add]
        norm_num
  linarith only [hf, tighter_tail]

/-- Both estimates hold on the whole positive interval, including
points below the lower endpoint used in the chord tests. -/
theorem Expansion.bounds (h : Expansion G c) {u : ℝ} (hu : u ∈ Ioo 0 6) :
    |10^386 * G (a*u) / u^3 - ChordSigns.test Result.table false u| < 1 / 10^17 ∧
    |10^386 * a * deriv G (a*u) / u^2 - ChordSigns.test Result.table true u| < 1 / 10^17 := by
  obtain ⟨h₀,h₁⟩ := normalized_sum h hu
  exact ⟨(remainder h false hu h₀).trans_lt total_tail, (remainder h true hu h₁).trans_lt total_tail⟩

/-- The five wider windows require independent endpoint and curvature
estimates. The paper obtains them by quadrature and complex bounds. -/
structure WideEstimates (G : ℝ → ℝ) : Prop where
  left : ∀ j, Chord.rising (.inl j) * G (ChordSigns.left j) < -(1/10^165)
  right : ∀ j, 1/10^165 < Chord.rising (.inl j) * G (ChordSigns.right j)
  diff2 : ∀ j v, v ∈ Icc (ChordSigns.left j) (ChordSigns.right j) →
    DifferentiableAt ℝ (deriv G) v
  curvature : ∀ j v, v ∈ Icc (ChordSigns.left j) (ChordSigns.right j) →
    |deriv (deriv G) v| ≤ 2*10^22

/-- The numerical hypothesis for all twelve pairs of short chords. -/
theorem chordNumerics {V : ℝ → ℝ} (h : Expansion (Chord.G V Chart.T) c)
    (w : WideEstimates (Chord.G V Chart.T)) : ChordNumerics V Result.table := by
  have hf (u : ℝ) (hu : u ∈ Ioo (1/20) 6) : u ∈ Ioo 0 6 :=
    ⟨lt_trans (by norm_num) hu.1, hu.2⟩
  exact ⟨Result.enclosed, fun u hu => (h.bounds (hf u hu)).1.le,
    fun u hu => (h.bounds (hf u hu)).2.le, w.left, w.right, w.diff2, w.curvature⟩


end
end Dyadic.Series
