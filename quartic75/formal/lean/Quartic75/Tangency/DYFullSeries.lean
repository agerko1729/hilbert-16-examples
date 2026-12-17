import Quartic75.Tangency.DYSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic remainder for the uncut central ovals

The series for M(u²)/(2π) is required only for 0 < u < 2a.
The series itself in u, continued through zero, gives the complex
remainder on the disk in z. We prove its convergence and the bound
used in Cheb.Tail. The series identity and coefficient estimates
are inputs.
-/

namespace Dyadic.FullSeries
noncomputable section
open Quartic75 Set Metric
open Dyadic.Series (degree)
set_option autoImplicit false

local notation "a" => Cheb.ordinary
local notation "S₀" => Cheb.normalScale a

/-- The coefficient of u^(2n+1) before normalization. -/
def oddCoeff (c : ℕ → ℝ) (n : ℕ) :=
  (-1 : ℝ)^(n+1) * (degree n : ℝ) * c (degree n) / 4

def term (D c : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  D n * u^(2*n) + oddCoeff c n * u^(2*n+1)

/-- Normalized even and odd coefficients in the variable 1+z. -/
def even (D : ℕ → ℝ) (i : Fin 12) := -D i.val * a^(2*i.val) / S₀

def odd (i : Fin 12) :=
  (-1 : ℝ)^i.val * (2*(i.val : ℝ)+3) * Result.raw (2*i.val+3) *
    a^(2*i.val+1) / (4*S₀)

structure Bounds (D c : ℕ → ℝ) : Prop where
  even : ∀ n, 12 ≤ n → |D n| ≤ 10^32 * 200000^n
  cauchy : ∀ n, 12 ≤ n → |c (degree n)| ≤ 16000^degree n

structure Expansion (M : ℝ → ℝ) (D c : ℕ → ℝ) : Prop extends Bounds D c where
  first : ∀ n < 12, c (degree n) = Result.raw (degree n)
  sum : ∀ u ∈ Ioo 0 (2*a), HasSum (fun n => term D c n u) (M (u^2) / (2*Real.pi))

variable {D c : ℕ → ℝ} {M G : ℝ → ℝ} {p : Fin 24 → ℝ}

/-- Reuse the same odd coefficient data as in the short-chord test. -/
theorem of_chord (h : Series.Expansion G c)
    (he : ∀ n, 12 ≤ n → |D n| ≤ 10^32 * 200000^n)
    (hs : ∀ u ∈ Ioo 0 (2*a), HasSum (fun n => term D c n u) (M (u^2) / (2*Real.pi))) :
    Expansion M D c := ⟨⟨he, h.cauchy⟩, h.first, hs⟩

private lemma apos : 0 < a := by linarith only [Cheb.ordinary_bounds.1]

private def W := 3*a

private lemma Wpos : 0 < W := mul_pos (by norm_num) apos

private lemma Wsmall : W ≤ 1/100000 := by
  unfold W
  linarith only [Cheb.ordinary_bounds.2]

private def arg (z : ℂ) := (a:ℂ)*(1+z)

private lemma arg_bound {z : ℂ} (hz : z ∈ ball 0 2) : ‖arg z‖ ≤ W := by
  have h : ‖1+z‖ ≤ 3 := by
    have ht := norm_add_le 1 z
    rw [norm_one] at ht
    linarith [mem_ball_zero_iff.mp hz]
  rw [arg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos apos, W, _root_.mul_comm 3]
  exact mul_le_mul_of_nonneg_left h apos.le

def complexTerm (D c : ℕ → ℝ) (n : ℕ) (z : ℂ) :=
  (D n:ℂ) * arg z ^ (2*n) + (oddCoeff c n:ℂ) * arg z ^ (2*n+1)

def remainder (D c : ℕ → ℝ) (z : ℂ) := ∑' n, complexTerm D c (n+12) z

private def highEven (n : ℕ) := 10^32 * (200000 * W^2)^n
private def highOdd (n : ℕ) := (degree n : ℝ) * 16000^2 * (16000*W)^(2*n+1)

private lemma even_step (n : ℕ) : highEven (n+1) ≤ highEven n * (1/4) := by
  have hw := Wpos
  have hu : 200000*W^2 ≤ (1/4 : ℝ) := by
    calc
      _ ≤ 200000 * (1/100000:ℝ)^2 := by gcongr; exact Wsmall
      _ ≤ _ := by norm_num
  unfold highEven
  rw [pow_succ (200000 * W^2), ← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private lemma odd_step (n : ℕ) : highOdd (n+1) ≤ highOdd n * (1/4) := by
  have hw := Wpos
  have hu : 16000*W ≤ (1/4 : ℝ) := by linarith only [Wsmall]
  have hk : (degree (n+1) : ℝ) ≤ 2 * (degree n : ℝ) := by
    exact_mod_cast (show degree (n+1) ≤ 2*degree n by unfold degree; omega)
  unfold highOdd
  rw [show 2*(n+1)+1=(2*n+1)+2 by omega, pow_add]
  calc
    _ ≤ (2*(degree n : ℝ)) * 16000^2 * ((16000*W)^(2*n+1) * (1/4)^2) := by gcongr
    _ = (degree n : ℝ) * 16000^2 * (16000*W)^(2*n+1) * (1/8) := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma geometric (n : ℕ) :
    highEven (n+12) + highOdd (n+12) ≤ (highEven 12 + highOdd 12) * (1/4)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+12=n+12+1 by omega, pow_succ, ← _root_.mul_assoc]
    exact (add_le_add (even_step _) (odd_step _)).trans
      (by rw [← _root_.add_mul]; exact mul_le_mul_of_nonneg_right ih (by norm_num))

-- The wider coefficient estimate for odd terms is absorbed into
-- the even majorant at the field's small value of a.
private lemma quarters : HasSum (fun n : ℕ => (1/4 : ℝ)^n) (4/3) := by
  convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/4 : ℝ)‖ < 1) using 1
  norm_num

private lemma absorb : 2 * highOdd 12 ≤ highEven 12 := by
  have hw := Wpos
  have hu : W ≤ 1/10^21 := by
    unfold W
    linarith only [Cheb.ordinary_bounds.2]
  have h : 54 * (16000:ℝ)^27 * W ≤ 10^32 * 200000^12 := by
    calc
      _ ≤ 54 * (16000:ℝ)^27 * (1/10^21) := by gcongr
      _ ≤ _ := by norm_num
  unfold highOdd highEven degree
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
  calc
    _ = (54 * (16000:ℝ)^27 * W) * W^24 := by ring
    _ ≤ (10^32 * 200000^12) * W^24 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private lemma majorant : (highEven 12 + highOdd 12)*(4/3) ≤ Cheb.tailBound a := by
  have hw := Wpos
  have hh := absorb
  calc
    _ ≤ 2 * highEven 12 := by linarith only [hh]
    _ ≤ Cheb.tailBound a := by
      change 2 * (10^32 * (200000 * W^2)^12) ≤
        2 * 10^32 * (200000 * W^2)^12 + 100 * (W / (3/1000))^27 / W^2
      rw [← _root_.mul_assoc]
      exact le_add_of_nonneg_right (by positivity)

private lemma odd_bound (h : Bounds D c) (n : ℕ) (hn : 12 ≤ n) :
    |oddCoeff c n| ≤ (degree n : ℝ) * 16000^degree n := by
  unfold oddCoeff
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, _root_.one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (h.cauchy n hn) (Nat.cast_nonneg _))

private lemma pair_bound (h : Bounds D c) (n : ℕ) (hn : 12 ≤ n)
    (z : ℂ) (hz : z ∈ ball 0 2) : ‖complexTerm D c n z‖ ≤ highEven n + highOdd n := by
  have hw := Wpos
  have ha := arg_bound hz
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (10^32 * 200000^n) * W^(2*n) := mul_le_mul (h.even n hn)
        (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity) (by positivity)
      _ = highEven n := by unfold highEven; rw [mul_pow, pow_mul]; ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (degree n : ℝ) * 16000^degree n * W^(2*n+1) := mul_le_mul (odd_bound h n hn)
        (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity) (by positivity)
      _ = highOdd n := by
        unfold highOdd
        rw [show degree n = (2*n+1)+2 by unfold degree; omega, pow_add, mul_pow]
        ring

private lemma major (h : Bounds D c) (n : ℕ) (z : ℂ) (hz : z ∈ ball 0 2) :
    ‖complexTerm D c (n+12) z‖ ≤ (highEven 12 + highOdd 12) * (1/4)^n :=
  (pair_bound h _ (by omega) z hz).trans (geometric n)

/-- The tail converges absolutely at every point of the complex disk. -/
theorem Bounds.hasSum (h : Bounds D c) (z : ℂ) (hz : z ∈ ball 0 2) :
    HasSum (fun n => complexTerm D c (n+12) z) (remainder D c z) :=
  ((quarters.mul_left (highEven 12 + highOdd 12)).summable.of_norm_bounded
    (fun n => major h n z hz)).hasSum

theorem Bounds.bound (h : Bounds D c) (z : ℂ) (hz : z ∈ ball 0 2) :
    ‖remainder D c z‖ ≤ Cheb.tailBound a :=
  ((h.hasSum z hz).norm_le_of_bounded (quarters.mul_left (highEven 12 + highOdd 12))
    (fun n => major h n z hz)).trans majorant

theorem Bounds.diff (h : Bounds D c) : DifferentiableOn ℂ (remainder D c) (ball 0 2) := by
  have hd (n : ℕ) : DifferentiableOn ℂ (complexTerm D c (n+12)) (ball 0 2) := by
    unfold complexTerm arg
    fun_prop
  exact Complex.differentiableOn_tsum_of_summable_norm
    (quarters.mul_left (highEven 12 + highOdd 12)).summable hd isOpen_ball (major h)

private lemma pair_real (z : ℝ) (n : ℕ) :
    complexTerm D c n z = (term D c n (a*(1+z)) : ℂ) := by
  unfold complexTerm term arg
  push_cast
  rfl

private lemma real_tail (h : Bounds D c) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n => term D c (n+12) (a*(1+z))) (remainder D c z).re := by
  have hb : (z:ℂ) ∈ ball 0 2 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans (by norm_num)
  simpa only [pair_real, Complex.ofReal_re] using Complex.hasSum_re (h.hasSum z hb)

/-- The coefficient bounds alone imply real summability. -/
theorem Bounds.summable (h : Bounds D c) {u : ℝ} (hu : u ∈ Ioo 0 (2*a)) :
    Summable (fun n => term D c n u) := by
  let z := u/a - 1
  have hz : |z| < 1 := by
    have h₀ := div_pos hu.1 apos
    have h₁ : u/a < 2 := (div_lt_iff₀ apos).mpr hu.2
    unfold z
    rw [abs_lt]
    constructor <;> linarith
  have hr := real_tail h z hz
  have he : a*(1+z) = u := by
    dsimp only [z]
    rw [show 1+(u/a-1) = u/a by ring, mul_div_cancel₀ _ apos.ne']
  rw [he] at hr
  exact (summable_nat_add_iff 12).mp hr.summable

private lemma finite_term (h : Expansion M D c) (i : Fin 12) (z : ℝ) :
    term D c i.val (a*(1+z)) =
      -S₀ * (even D i*(1+z)^(2*i.val) + odd i*(1+z)^(2*i.val+1)) := by
  have hs : S₀ ≠ 0 := (lt_trans (by positivity) (Cheb.normalScale_lower Cheb.ordinary_bounds.1)).ne'
  unfold term oddCoeff even odd
  rw [h.first _ i.isLt]
  simp only [degree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ (-1:ℝ)]
  field_simp
  ring

/-- Obtain the exact tail hypothesis used by the sixteen-window proof.
The polynomial identity supplies the change from powers of 1+z to z. -/
theorem tail (h : Expansion M D c)
    (hp : ∀ z : ℝ, Cheb.poly p z =
      ∑ i : Fin 12, (even D i*(1+z)^(2*i.val) + odd i*(1+z)^(2*i.val+1))) :
    Cheb.Tail a M p (remainder D c) := by
  refine ⟨h.toBounds.diff, h.toBounds.bound, ?_⟩
  intro z hz
  have hu : a*(1+z) ∈ Ioo 0 (2*a) := by
    rw [_root_.mul_comm 2]
    refine ⟨mul_pos apos ?_, mul_lt_mul_of_pos_left ?_ apos⟩
    · linarith [(abs_lt.mp hz).1]
    · linarith [(abs_lt.mp hz).2]
  have hs := (hasSum_nat_add_iff' 12).mpr (h.sum _ hu)
  have heq := hs.unique (real_tail h.toBounds z hz)
  have hf : ∑ n ∈ Finset.range 12, term D c n (a*(1+z)) = -S₀ * Cheb.poly p z := by
    rw [← Fin.sum_univ_eq_sum_range, hp, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => finite_term h i z)
  rw [hf, show (a*(1+z))^2 = Cheb.energy 0 a z by unfold Cheb.energy; ring] at heq
  exact sub_eq_iff_eq_add'.mp heq


end
end Dyadic.FullSeries
