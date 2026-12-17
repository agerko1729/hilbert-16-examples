import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sixteen robust sign changes at the full central ovals

After rescaling, a uniform error of at most (1/200) in both value and
derivative suffices. The interval endpoints are exact rationals. The
derivative estimate uses the polynomial energy identity, so it applies
throughout each closed interval.
-/

namespace Quartic75.Cheb

open Set

/-- Four doublings give the sixteenth Chebyshev polynomial. -/
def double (x : ℝ) : ℝ := 2 * x ^ 2 - 1
def T16 (x : ℝ) : ℝ := double (double (double (double x)))

theorem T16_eq (x : ℝ) : T16 x = (Polynomial.Chebyshev.T ℝ 16).eval x := by
  open Polynomial Polynomial.Chebyshev in
  rw [show (16:ℤ) = 2 * (2 * (2 * 2)) by norm_num, T_mul, T_mul, T_mul, T_two]
  simp only [T16, double, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]

private theorem double_unit (x : ℝ) (h : |x| ≤ 1) : |double x| ≤ 1 := by
  rw [abs_le] at h ⊢
  unfold double
  constructor <;> nlinarith [sq_nonneg x]

private theorem double_lip (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |double x - double y| ≤ 4 * |x - y| := by
  rw [show double x - double y = (2 * (x + y)) * (x - y) by unfold double; ring,
    abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

theorem T16_lip (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |T16 x - T16 y| ≤ 256 * |x - y| := by
  have hx₁ := double_unit x hx
  have hx₂ := double_unit _ hx₁
  have hy₁ := double_unit y hy
  have hy₂ := double_unit _ hy₁
  unfold T16
  linarith only [double_lip x y hx hy, double_lip _ _ hx₁ hy₁, double_lip _ _ hx₂ hy₂,
    double_lip _ _ (double_unit _ hx₂) (double_unit _ hy₂)]

private theorem double_deriv (x : ℝ) : HasDerivAt double (4 * x) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul 2).sub_const 1 using 1
  simp only [id_eq]
  ring

theorem T16_deriv (x : ℝ) :
    HasDerivAt T16
      (4 * double (double (double x)) * (4 * double (double x) * (4 * double x * (4 * x)))) x :=
  (double_deriv _).comp x ((double_deriv _).comp x
    ((double_deriv _).comp x (double_deriv _)))

private theorem double_energy (x : ℝ) :
    (1 - x ^ 2) * (4 * x) ^ 2 = 4 * (1 - (double x) ^ 2) := by
  unfold double
  ring

theorem T16_energy (x : ℝ) :
    (1 - x ^ 2) * (deriv T16 x) ^ 2 = 256 * (1 - (T16 x) ^ 2) := by
  rw [(T16_deriv x).deriv]
  unfold T16
  let a := double x
  let b := double a
  let c := double b
  change (1 - x ^ 2) * (4*c*(4*b*(4*a*(4*x))))^2 = 256*(1 - (double c)^2)
  calc
    _ = (1 - x^2)*(4*x)^2 * ((4*a)^2*(4*b)^2*(4*c)^2) := by ring
    _ = 4*((1 - a^2)*(4*a)^2)*((4*b)^2*(4*c)^2) := by rw [double_energy]; ring
    _ = 16*((1 - b^2)*(4*b)^2)*(4*c)^2 := by rw [double_energy]; ring
    _ = 64*((1 - c^2)*(4*c)^2) := by rw [double_energy]; ring
    _ = _ := by rw [double_energy]; ring

/-- Midpoints on a grid of mesh 1/100000. -/
def node : Fin 16 → ℤ :=
  ![-99518,-95694,-88192,-77301,-63439,-47140,-29028,-9802,
     9802,29028,47140,63439,77301,88192,95694,99518]

noncomputable def center (i : Fin 16) : ℝ := (node i : ℝ) / 100000
noncomputable def left (i : Fin 16) : ℝ := center i - 1 / 1000
noncomputable def right (i : Fin 16) : ℝ := center i + 1 / 1000

private theorem node_bound : ∀ i : Fin 16, -99518 ≤ node i ∧ node i ≤ 99518 := by decide

theorem window (i : Fin 16) :
    -(999 / 1000 : ℝ) < left i ∧ left i < right i ∧ right i < 999 / 1000 := by
  have hx : (-99518 : ℝ) ≤ node i ∧ (node i : ℝ) ≤ 99518 := by
    exact_mod_cast node_bound i
  unfold left right center
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem node_gap : ∀ i : Fin 15, node i.castSucc + 200 < node i.succ := by decide

theorem separated {i j : Fin 16} (h : i < j) : right i < left j := by
  have mono : StrictMono (fun i : Fin 16 ↦ node i - 200 * (i.val : ℤ)) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      have hk := node_gap k
      dsimp
      omega
  have hn := mono h
  have hg : node i + 200 < node j := by
    dsimp at hn
    omega
  have hh : (node i : ℝ) + 200 < node j := by exact_mod_cast hg
  unfold right left center
  linarith

/-- Numerator of one doubling at argument `a/b`. -/
private def nd (a b : ℤ) : ℤ := 2 * a ^ 2 - b ^ 2

/-- T16 at mesh points, scaled to an integer by 10^80. -/
private def grid (a : ℤ) : ℤ :=
  nd (nd (nd (nd a 100000) (10^10)) (10^20)) (10^40)

private theorem nd_eval (a b : ℤ) (h : b ≠ 0) :
    double ((a : ℝ) / b) = (nd a b : ℝ) / (b ^ 2 : ℤ) := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [double, nd, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  field_simp

private theorem grid_eval (a : ℤ) :
    T16 ((a : ℝ) / 100000) = (grid a : ℝ) / 10^80 := by
  have h₁ := nd_eval a 100000 (by norm_num)
  have h₂ := nd_eval (nd a 100000) (10^10) (by norm_num)
  have h₃ := nd_eval (nd (nd a 100000) (10^10)) (10^20) (by norm_num)
  have h₄ := nd_eval (nd (nd (nd a 100000) (10^10)) (10^20)) (10^40) (by norm_num)
  simp only [Int.cast_ofNat, Int.cast_pow] at h₁ h₂ h₃ h₄
  unfold T16 grid
  rw [h₁,show (100000:ℝ)^2 = 10^10 by norm_num,h₂,← pow_mul,h₃,← pow_mul,h₄,← pow_mul]

private theorem grid_checks : ∀ i : Fin 16,
    |grid (node i)| < 10^77 ∧
    ((15*10^77 < grid (node i - 100) ∧ grid (node i + 100) < -(15*10^77)) ∨
    (grid (node i - 100) < -(15*10^77) ∧ 15*10^77 < grid (node i + 100))) :=
  by decide +kernel

theorem T16_center (i : Fin 16) : |T16 (center i)| < (1 : ℝ) / 1000 := by
  have h : |(grid (node i) : ℝ)| < (10:ℝ)^77 := by
    exact_mod_cast (grid_checks i).1
  rw [center, grid_eval, abs_div, abs_of_pos (show 0 < (10:ℝ)^80 by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem T16_endpoints (i : Fin 16) :
    ((3 / 200 : ℝ) < T16 (left i) ∧ T16 (right i) < -(3 / 200)) ∨
    (T16 (left i) < -(3 / 200) ∧ (3 / 200 : ℝ) < T16 (right i)) := by
  have l : left i = ((node i - 100 : ℤ) : ℝ) / 100000 := by
    unfold left center
    push_cast
    ring
  have r : right i = ((node i + 100 : ℤ) : ℝ) / 100000 := by
    unfold right center
    push_cast
    ring
  have h :
      ((15*10^77 : ℝ) < grid (node i - 100) ∧ (grid (node i + 100) : ℝ) < -(15*10^77)) ∨
      ((grid (node i - 100) : ℝ) < -(15*10^77) ∧ (15*10^77 : ℝ) < grid (node i + 100)) := by
    exact_mod_cast (grid_checks i).2
  rw [l, r, grid_eval, grid_eval]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem in_domain {i : Fin 16} {x : ℝ} (h : x ∈ Icc (left i) (right i)) :
    |x| ≤ 999 / 1000 :=
  abs_le.mpr ⟨le_trans (window i).1.le h.1, le_trans h.2 (window i).2.2.le⟩

theorem T16_window {i : Fin 16} {x : ℝ} (hx : x ∈ Icc (left i) (right i)) :
    |T16 x| < (257:ℝ)/1000 := by
  have hxc : center i ∈ Icc (left i) (right i) := by
    unfold left right
    constructor <;> linarith
  have hgap : |x - center i| ≤ 1 / 1000 := by
    rcases hx with ⟨hl, hr⟩
    unfold left at hl
    unfold right at hr
    apply abs_le.mpr
    constructor <;> linarith
  have hw := T16_lip x (center i)
    ((in_domain hx).trans (by norm_num)) ((in_domain hxc).trans (by norm_num))
  linarith only [hw, hgap, T16_center i, abs_sub_abs_le_abs_sub (T16 x) (T16 (center i))]

theorem T16_slope {i : Fin 16} {x : ℝ} (hx : x ∈ Icc (left i) (right i)) :
    15 < |deriv T16 x| := by
  have h := abs_lt.mp (T16_window hx)
  have g : 225 < 256 * (1 - (T16 x)^2) := by nlinarith [h.1,h.2]
  rw [← T16_energy x] at g
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  nlinarith only [h₁,h₂,g,sq_nonneg (x * deriv T16 x)]

/-- The error is measured in the rescaled argument and displacement. -/
structure Close (g : ℝ → ℝ) : Prop where
  diff : ∀ x, |x| ≤ 999 / 1000 → DifferentiableAt ℝ g x
  value : ∀ x, |x| ≤ 999 / 1000 → |g x - T16 x| ≤ 1 / 200
  slope : ∀ x, |x| ≤ 999 / 1000 → |deriv g x - deriv T16 x| ≤ 1 / 200

variable {g : ℝ → ℝ}

theorem Close.margin (h : Close g) (i : Fin 16) :
    ((1 / 100 : ℝ) < g (left i) ∧ g (right i) < -(1 / 100)) ∨
    (g (left i) < -(1 / 100) ∧ (1 / 100 : ℝ) < g (right i)) := by
  have hl := abs_le.mp (h.value _ (in_domain ⟨le_rfl, (window i).2.1.le⟩))
  have hr := abs_le.mp (h.value _ (in_domain ⟨(window i).2.1.le, le_rfl⟩))
  rcases T16_endpoints i with ⟨al,ar⟩ | ⟨al,ar⟩
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem Close.opposite (h : Close g) (i : Fin 16) : g (left i) * g (right i) < 0 := by
  rcases h.margin i with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · apply mul_neg_of_pos_of_neg <;> linarith
  · apply mul_neg_of_neg_of_pos <;> linarith

theorem Close.on_window (h : Close g) (i : Fin 16) :
    ContinuousOn g (Icc (left i) (right i)) :=
  fun x hx ↦ (h.diff x (in_domain hx)).continuousAt.continuousWithinAt

theorem Close.simple (h : Close g) {i : Fin 16} {x : ℝ} (hx : x ∈ Icc (left i) (right i)) :
    14 < |deriv g x| := by
  have hd := abs_sub_abs_le_abs_sub (deriv T16 x) (deriv g x)
  rw [abs_sub_comm] at hd
  linarith only [hd, T16_slope hx, h.slope x (in_domain hx)]

theorem Close.one_root (h : Close g) (i : Fin 16) :
    ∃ x ∈ Ioo (left i) (right i), g x = 0 ∧
      ∀ y ∈ Icc (left i) (right i), g y = 0 → y = x := by
  have hab := (window i).2.1.le
  have hc := h.on_window i
  have hz : (0:ℝ) ∈ g '' Ioo (left i) (right i) := by
    rcases h.margin i with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact intermediate_value_Ioo' hab hc ⟨by linarith, by linarith⟩
    · exact intermediate_value_Ioo hab hc ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, h₀⟩ := hz
  refine ⟨x, hx, h₀, ?_⟩
  intro y hy hy₀
  have distinct (u v : ℝ) (hu : left i ≤ u) (hv : v ≤ right i) (hl : u < v) : g u ≠ g v := by
    intro he
    obtain ⟨c, hc', hd⟩ := exists_deriv_eq_zero hl (hc.mono (Icc_subset_Icc hu hv)) he
    have hh := h.simple (i := i) ⟨le_trans hu hc'.1.le, le_trans hc'.2.le hv⟩
    rw [hd, abs_zero] at hh
    linarith only [hh]
  rcases lt_trichotomy y x with hlt | hEq | hgt
  · exact (distinct y x hy.1 hx.2.le hlt (hy₀.trans h₀.symm)).elim
  · exact hEq
  · exact (distinct x y hx.1.le hy.2 hgt (h₀.trans hy₀.symm)).elim

/-- The sixteen ordered windows have distinct simple zeros. -/
theorem Close.simple_roots (h : Close g) :
    ∃ r : Fin 16 → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Ioo (left i) (right i) ∧ g (r i) = 0 ∧ 14 < |deriv g (r i)| ∧
      ∀ y ∈ Icc (left i) (right i), g y = 0 → y = r i := by
  choose r hr hz hu using h.one_root
  refine ⟨r, ?_, fun i ↦ ⟨hr i, hz i, h.simple (Ioo_subset_Icc_self (hr i)), hu i⟩⟩
  exact fun i j hij ↦ (hr i).2.trans ((separated hij).trans (hr j).1)

end Quartic75.Cheb
