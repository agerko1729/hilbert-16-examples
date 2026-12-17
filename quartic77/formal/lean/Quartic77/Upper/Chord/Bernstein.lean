import Quartic77.Model.Squeeze

/-! # Polynomial positivity via a homography of the positive ray -/
namespace Quartic77.Chord.Ray
open Set Tangency.IntPoly
set_option autoImplicit false

def bin (c : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => linear c c 0 (bin c n)

def lift (a b c : ℤ) : List ℤ → List ℤ
  | [] => []
  | t::p => Row.plus (Row.scale t (bin c (p.length+1))) (linear a b 0 (lift a b c p))

def nonneg : List ℤ → Bool
  | [] => true
  | t::p => decide (0 ≤ t) && nonneg p

def check (a b c : ℤ) (p : List ℤ) : Prop :=
  0 < c ∧ a < b ∧ nonneg (lift a b c p) = true
  deriving Decidable

theorem bin_val (c : ℤ) (k : ℕ) (z : ℝ) : eval (bin c k) z = ((c:ℝ)*(1+z))^k := by
  induction k with
  | zero => simp [bin,eval]
  | succ k ih => rw [bin,eval_linear,ih,Int.cast_zero,pow_succ]; ring

theorem lift_val (a b c : ℤ) (p : List ℤ) (z : ℝ) (h : (c:ℝ)*(1+z) ≠ 0) :
    eval (lift a b c p) z = ((c:ℝ)*(1+z))^p.length * eval p ((a+b*z)/(c*(1+z))) := by
  induction p with
  | nil => simp [lift,eval]
  | cons t p ih =>
    rw [lift,Row.plus_eval,Row.scale_eval,bin_val,eval_linear,ih,eval,List.length_cons,
      Int.cast_zero,pow_succ]
    generalize hA : (c:ℝ)*(1+z) = A at h ⊢
    field_simp
    ring

theorem nonneg_val (p : List ℤ) (z : ℝ) (h : nonneg p = true) (hz : 0 ≤ z) :
    0 ≤ eval p z := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    rw [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg h.1) (mul_nonneg hz (ih h.2))

theorem check.holds {a b c : ℤ} {p : List ℤ} (h : check a b c p)
    {x : ℝ} (hl : (a:ℝ)/c ≤ x) (hr : x ≤ (b:ℝ)/c) : 0 ≤ eval p x := by
  have hc : 0 < (c:ℝ) := by exact_mod_cast h.1
  have ho : (a:ℝ)/c < (b:ℝ)/c := div_lt_div_of_pos_right (by exact_mod_cast h.2.1) hc
  let s := {x | 0 ≤ eval p x}
  have hs : Ico ((a:ℝ)/c) ((b:ℝ)/c) ⊆ s := by
    rintro y ⟨hy,hz⟩
    have ha := (div_le_iff₀ hc).mp hy
    have hb : 0 < (b:ℝ)-y*c := sub_pos.mpr ((lt_div_iff₀ hc).mp hz)
    let t := (y*c-a)/((b:ℝ)-y*c)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hb.le
    have hi : 0 < (c:ℝ)*(1+t) := by positivity
    have hv : (a+b*t)/(c*(1+t)) = y := by
      apply (div_eq_iff hi.ne').mpr
      have hw : t*((b:ℝ)-y*c)=y*c-a := div_mul_cancel₀ _ hb.ne'
      linear_combination hw
    have hn := nonneg_val _ _ h.2.2 ht
    rw [lift_val _ _ _ _ _ hi.ne',hv] at hn
    exact nonneg_of_mul_nonneg_right hn (pow_pos hi _)
  have hc' : IsClosed s := isClosed_le continuous_const
    (continuous_iff_continuousAt.mpr (fun x => (derivative p x).continuousAt))
  have hw := closure_minimal hs hc'
  rw [closure_Ico ho.ne] at hw
  exact hw ⟨hl,hr⟩

end Quartic77.Chord.Ray
