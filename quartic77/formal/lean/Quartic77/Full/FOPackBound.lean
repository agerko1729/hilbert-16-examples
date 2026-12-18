import Quartic77.Full.FOPack

/-! # Residual bounds from a single coarse rounding test -/
namespace Full77.Pack
open MidChord.Poly
set_option autoImplicit false

theorem digit_error (k : ℕ) (c : ℤ) :
    |c - digit k c * unit k| ≤ unit k/2 := by
  have hs := unit_pos k
  have h := Int.ediv_mul_add_emod (c + unit k/2) (unit k)
  have hp := Int.emod_nonneg (c + unit k/2) hs.ne'
  have hq := Int.emod_lt_of_pos (c + unit k/2) hs
  rw [digit,abs_le]
  omega

theorem digit_le (k : ℕ) (c : ℤ) : |digit k c| ≤ |c| := by
  have hs := unit_pos k
  have hp := abs_sub_abs_le_abs_sub (digit k c * unit k) c
  rw [abs_mul, abs_of_pos hs, abs_sub_comm] at hp
  have hq := digit_error k c
  by_contra! hr
  have hx := mul_le_mul_of_nonneg_right (show |c|+1 ≤ |digit k c| by omega) hs.le
  have hy := mul_le_mul_of_nonneg_left (show 1 ≤ unit k by omega) (abs_nonneg c)
  rw [add_mul,one_mul] at hx
  rw [mul_one] at hy
  omega

theorem wt_rounded_le (k : ℕ) (p : P) : wt (rounded k p) ≤ wt p := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    change wt (digit k c :: rounded k p) ≤ wt (c::p)
    rw [wt_cons,wt_cons]
    exact add_le_add (digit_le k c) ih

theorem wt_rounded (k : ℕ) (p : P) :
    wt (rounded k p) * unit k ≤ wt p + (p.length:ℤ) * (unit k/2) := by
  induction p with
  | nil => simp [wt,rounded]
  | cons c p ih =>
    change wt (digit k c :: rounded k p) * unit k ≤ _
    rw [wt_cons,wt_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h := abs_sub_abs_le_abs_sub (digit k c * unit k) c
    rw [abs_mul, abs_of_pos (unit_pos k), abs_sub_comm] at h
    linarith only [ih, h, digit_error k c]

private theorem pair_zero {x z b : ℤ} (hx : |x| < b) (he : x+b*z=0) : x=0 ∧ z=0 := by
  have hb : 0 < b := lt_of_le_of_lt (abs_nonneg _) hx
  have h : z=0 := by
    by_contra hn
    have hu := abs_pos.mpr hn
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ |z| by omega) hb.le
    have hq : |x| = b*|z| := by
      rw [show x = -(b*z) by linarith only [he],abs_neg,abs_mul,abs_of_pos hb]
    rw [mul_one, ← hq] at hp
    exact hx.not_ge hp
  subst z
  simpa using he

theorem code_zero_bound (b k : ℕ) (p : P) (hp : wt p < unit b)
    (hz : atZ (rounded k p) (unit b) = 0) : wt p ≤ (p.length:ℤ) * (unit k/2) := by
  induction p with
  | nil => simp [wt]
  | cons c p ih =>
    rw [wt_cons] at hp ⊢
    have hq : |digit k c| < unit b := by linarith only [digit_le k c,hp,wt_nn p]
    obtain ⟨hd,he⟩ := pair_zero (z:=atZ (rounded k p) (unit b)) hq hz
    have hh := digit_error k c
    rw [hd,zero_mul,sub_zero] at hh
    have ht := ih (by linarith only [hp,abs_nonneg c]) he
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hh,ht]

theorem round_zero (b k n : ℕ) (p : P) (hk : k+1 < b) (hp : 4*wt p < unit b)
    (hn : p.length ≤ n) (hz : round b k n (atZ p (unit b)) = 0) :
    wt p ≤ (n:ℤ) * (unit k/2) := by
  rw [round_eq_pad b k n p hk hp hn] at hz
  refine (code_zero_bound b k p (by linarith only [hp,wt_nn p]) hz).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by have := unit_pos k; omega)

#print axioms round_zero
end Full77.Pack
