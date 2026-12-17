import Quartic77.Model.IntegerPoly
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Real sign and derivative margins

A window is specified in units of 1/2100 and its tolerance in units
of 10⁻¹⁰. The estimates are for the signed, normalized displacement.
-/

namespace Quartic77.Tangency
open Set

structure Window where
  center : ℤ
  radius : ℤ
  rising : Bool
  tolerance : ℤ

namespace Window

noncomputable def atUnit (w : Window) (x : ℝ) : ℝ :=
  ((w.center : ℝ) + w.radius*x)/2100

noncomputable def left (w : Window) : ℝ := w.atUnit (-1)
noncomputable def right (w : Window) : ℝ := w.atUnit 1
def dir (w : Window) : ℝ := IntPoly.direction w.rising
noncomputable def tol (w : Window) : ℝ := (w.tolerance : ℝ)/10^10

theorem dir_cases (w : Window) : w.dir = 1 ∨ w.dir = -1 := by
  simp only [dir, IntPoly.direction]
  split <;> simp

theorem atUnit_deriv (w : Window) (x : ℝ) :
    HasDerivAt w.atUnit ((w.radius : ℝ)/2100) x := by
  simpa only [mul_one] using
    ((((hasDerivAt_id' x).const_mul (w.radius : ℝ)).const_add (w.center : ℝ)).div_const 2100)

theorem unit_cover (w : Window) {x : ℝ} (hx : x ∈ Icc w.left w.right) :
    ∃ u : ℝ, |u| ≤ 1 ∧ w.atUnit u = x := by
  have hc : ContinuousOn w.atUnit (Icc (-1) 1) :=
    fun u _ => (w.atUnit_deriv u).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc hx
  exact ⟨u, abs_le.mpr hu, he⟩

theorem separated (w v : Window) (h : w.center+w.radius < v.center-v.radius) :
    w.right < v.left := by
  have hr : (w.center : ℝ)+w.radius < (v.center : ℝ)-v.radius := by exact_mod_cast h
  unfold right left atUnit
  linarith

end Window

/-- Both endpoint margins and a uniform sign for the model derivative. -/
structure Tests (w : Window) (B : ℝ → ℝ) : Prop where
  width : w.left < w.right
  tol_pos : 0 < w.tol
  diff : ∀ x, DifferentiableAt ℝ B x
  left : w.dir * B w.left < -w.tol
  right : w.tol < w.dir * B w.right
  slope : ∀ x ∈ Icc w.left w.right, w.tol < w.dir * deriv B x

namespace Tests
variable {w : Window} {B : ℝ → ℝ}

theorem opposite (h : Tests w B) : B w.left * B w.right < 0 := by
  have hl := h.left
  have hr := h.right
  have hp := h.tol_pos
  rcases w.dir_cases with e | e <;> rw [e] at hl hr
  · apply mul_neg_of_neg_of_pos <;> linarith
  · apply mul_neg_of_pos_of_neg <;> linarith

private theorem abs_of_signed {v : ℝ} (h : w.tol < w.dir * v) : w.tol < |v| := by
  rcases w.dir_cases with e | e <;> rw [e] at h
  · linarith only [h, le_abs_self v]
  · linarith only [h, neg_le_abs v]

theorem left_abs (h : Tests w B) : w.tol < |B w.left| := by
  have hs : w.tol < w.dir * (-B w.left) := by linarith only [h.left]
  simpa only [abs_neg] using abs_of_signed hs

theorem right_abs (h : Tests w B) : w.tol < |B w.right| :=
  abs_of_signed h.right

theorem slope_abs (h : Tests w B) {x : ℝ} (hx : x ∈ Icc w.left w.right) :
    w.tol < |deriv B x| :=
  abs_of_signed (h.slope x hx)

end Tests

noncomputable def period (p : List ℤ) (den : ℤ) (D x : ℝ) : ℝ :=
  D * IntPoly.eval p (21*x) / den

theorem period_diff (p : List ℤ) (den : ℤ) (D x : ℝ) :
    DifferentiableAt ℝ (period p den D) x :=
  ((((IntPoly.derivative p (21*x)).comp x
    ((hasDerivAt_id' x).const_mul 21)).const_mul D).div_const (den : ℝ)).differentiableAt

def valid (p : List ℤ) (den : ℤ) (w : Window) : Prop :=
  0 < w.radius ∧ w.radius ≤ 2100 ∧ 0 < w.tolerance ∧ 0 < den ∧
    w.tolerance * (den * 100^p.length) <
      3060000 * IntPoly.margin w.rising (IntPoly.translate w.center w.radius p) * 10^10

instance (p : List ℤ) (den : ℤ) (w : Window) : Decidable (valid p den w) := by
  unfold valid
  infer_instance

/-- All large integer checks are on affine transforms computed by the
kernel. This theorem connects them to the polynomial in the original
real argument. -/
theorem tests_of_valid {p : List ℤ} {den : ℤ} {w : Window} {D : ℝ}
    (hD : 3060000 ≤ D) (h : valid p den w) : Tests w (period p den D) := by
  rcases h with ⟨hw, hw', ht, hden, hbound⟩
  have wpos : (0:ℝ) < w.radius := by exact_mod_cast hw
  have wr : (w.radius : ℝ) ≤ 2100 := by exact_mod_cast hw'
  have tp : 0 < w.tol := by unfold Window.tol; positivity
  have dn : (0:ℝ) < den := by exact_mod_cast hden
  let q := IntPoly.translate w.center w.radius p
  let M := IntPoly.margin w.rising q
  let N : ℝ := (den : ℝ)*100^p.length
  have npos : 0 < N := by unfold N; positivity
  have hm : 0 < M := by
    have hg : 0 < w.tolerance * (den * 100^p.length) := by positivity
    change w.tolerance * (den * 100^p.length) < 3060000*M*10^10 at hbound
    omega
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have sc : 0 < D/N := div_pos hd npos
  have lower : w.tol < D/N*(M:ℝ) := by
    have hh : (w.tolerance : ℝ)*N < 3060000*(M:ℝ)*10^10 := by
      unfold N
      exact_mod_cast hbound
    have hh' := mul_le_mul_of_nonneg_right hD hp.le
    rw [div_mul_eq_mul_div, lt_div_iff₀ npos]
    unfold Window.tol
    linarith only [hh, hh']
  have eqn (x : ℝ) :
      period p den D (w.atUnit x) = D/N*IntPoly.eval q x := by
    unfold period Window.atUnit q N
    rw [IntPoly.eval_translate]
    rw [show (21:ℝ)*(((w.center:ℝ)+w.radius*x)/2100) =
      ((w.center:ℝ)+w.radius*x)/100 by ring]
    field_simp
  obtain ⟨hl,hr,hs⟩ := IntPoly.margin_bound w.rising q hm
  change w.dir * IntPoly.eval q (-1) ≤ -(M:ℝ) at hl
  change (M:ℝ) ≤ w.dir * IntPoly.eval q 1 at hr
  refine ⟨?_, tp, period_diff p den D, ?_, ?_, ?_⟩
  · unfold Window.left Window.right Window.atUnit
    linarith
  · rw [Window.left, eqn]
    have he := mul_le_mul_of_nonneg_left hl sc.le
    linarith only [he, lower]
  · rw [Window.right, eqn]
    have he := mul_le_mul_of_nonneg_left hr sc.le
    linarith only [he, lower]
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := w.unit_cover hx
    have hd1 := (period_diff p den D (w.atUnit u)).hasDerivAt.comp u (w.atUnit_deriv u)
    have hd2 := (IntPoly.derivative q u).const_mul (D/N)
    have eqf : period p den D ∘ w.atUnit = fun x => D/N*IntPoly.eval q x :=
      funext eqn
    rw [eqf] at hd1
    have eqd := hd1.unique hd2
    have hsu := hs u hu
    change (M:ℝ) ≤ w.dir * IntPoly.slope q u at hsu
    have hp' : w.tol < w.dir * deriv (period p den D) (w.atUnit u) * ((w.radius:ℝ)/2100) := by
      rw [mul_assoc, eqd, mul_left_comm]
      exact lower.trans_le (mul_le_mul_of_nonneg_left hsu sc.le)
    by_contra! hb
    have he := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (w.radius : ℝ)/2100)
    have he' := mul_le_mul_of_nonneg_left (by linarith : (w.radius : ℝ)/2100 ≤ 1) tp.le
    linarith only [hp',he,he']

end Quartic77.Tangency
