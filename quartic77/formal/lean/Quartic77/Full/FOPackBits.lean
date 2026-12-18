import Quartic75.Center.WCPackedBase

/-! # Separating the binary blocks of a polynomial encoding -/
namespace Full77.Pack
open MidChord.Poly
set_option autoImplicit false

def unit (n : ℕ) : ℤ := 2^n
def ones (b n : ℕ) : ℤ := (unit (b*n)-1)/(unit b-1)

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity

theorem unit_add (a b : ℕ) : unit (a+b) = unit a * unit b := pow_add 2 a b

theorem unit_one {n : ℕ} (hn : 0 < n) : 1 < unit n := by
  rw [show n = (n-1)+1 by omega,unit_add,show unit 1 = 2 by decide]
  have := unit_pos (n-1)
  omega

theorem ones_zero (b : ℕ) : ones b 0 = 0 := by simp [ones,unit]

private theorem ones_prod {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ones b n * (unit b-1) = unit (b*n)-1 := by
  have hp : unit b-1 ≠ 0 := by have := unit_one hb; omega
  unfold ones
  apply Int.ediv_mul_cancel
  induction n with
  | zero => simp [unit]
  | succ n ih =>
    rw [Nat.mul_succ,unit_add]
    obtain ⟨w,hw⟩ := ih
    exact ⟨w*unit b + 1, by linear_combination unit b * hw⟩

theorem ones_succ {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ones b (n+1) = unit b * ones b n + 1 := by
  have hp : unit b-1 ≠ 0 := by have := unit_one hb; omega
  apply mul_right_cancel₀ hp
  rw [ones_prod hb,Nat.mul_succ,unit_add]
  linear_combination -unit b * ones_prod hb n

theorem ones_nn (b n : ℕ) : 0 ≤ ones b n := by
  have hp := unit_pos b
  have hn := unit_pos (b*n)
  exact Int.ediv_nonneg (by omega) (by omega)

private lemma and_split {b u v : ℕ} (hu : u < 2^b) (hv : v < 2^b) (x y : ℕ) :
    (2^b*x+u) &&& (2^b*y+v) = 2^b*(x &&& y) + (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ht : u &&& v < 2^b := Nat.and_le_left.trans_lt hu
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ hu,Nat.testBit_two_pow_mul_add _ hv,
    Nat.testBit_two_pow_mul_add _ ht]
  split <;> rw [Nat.testBit_and]

theorem mask_step {b k : ℕ} {u x y : ℤ} (hu : 0 ≤ u) (hu' : u < unit b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : unit k ≤ unit b) :
    (((unit b*x+u).toNat &&& (unit b*y+(unit k-1)).toNat : ℕ) : ℤ) =
      unit b * ((x.toNat &&& y.toNat : ℕ) : ℤ) + u % unit k := by
  have h : ∀ (n : ℕ), ((2^n:ℕ):ℤ) = unit n := by intro n; simp [unit]
  have hs : 0 < (2:ℕ)^k := by positivity
  have hv : ((2^k-1:ℕ):ℤ) = unit k-1 := by rw [Nat.cast_sub hs,h,Nat.cast_one]
  have he₁ : (unit b*x+u).toNat = 2^b*x.toNat+u.toNat := by
    rw [← Int.toNat_natCast (2^b*x.toNat+u.toNat)]
    simp only [Nat.cast_add,Nat.cast_mul,h,Int.toNat_of_nonneg hu,Int.toNat_of_nonneg hx]
  have he₂ : (unit b*y+(unit k-1)).toNat = 2^b*y.toNat+(2^k-1) := by
    rw [← Int.toNat_natCast (2^b*y.toNat+(2^k-1))]
    simp only [Nat.cast_add,Nat.cast_mul,h,Int.toNat_of_nonneg hy,hv]
  have hl : u.toNat < 2^b := by have := h b; omega
  have hr : 2^k-1 < (2:ℕ)^b := by have := h b; omega
  rw [he₁,he₂,and_split hl hr,Nat.and_two_pow_sub_one_eq_mod,
    Nat.cast_add,Nat.cast_mul,Int.natCast_emod,h,h,Int.toNat_of_nonneg hu]

theorem unit_room {b k : ℕ} (hk : k+1 < b) : 4 * unit k ≤ unit b := by
  rw [show b = (k+2)+(b-(k+2)) by omega,unit_add,unit_add,
    show unit 2 = 4 by decide]
  have hp := unit_pos k
  have hr := unit_pos (b-(k+2))
  have := mul_le_mul_of_nonneg_left (show 1 ≤ unit (b-(k+2)) by omega) hp.le
  linarith only [this]

def bias (b k : ℕ) := unit b/2 + unit k/2

theorem bias_room {b k : ℕ} (hk : k+1 < b) {c : ℤ} (hc : 4*|c| < unit b) :
    0 ≤ c + bias b k ∧ c + bias b k < unit b := by
  have hs := unit_pos k
  have hr := unit_room hk
  have hl := neg_abs_le c
  have hu := le_abs_self c
  unfold bias
  omega

theorem bias_rem {b k : ℕ} (hk : k+1 < b) (c : ℤ) :
    (c+bias b k) % unit k = (c+unit k/2) % unit k := by
  have h : unit b / 2 = unit k * unit (b-1-k) := by
    conv_lhs => rw [show b = k + (b-1-k) + 1 by omega,unit_add,unit_add,
      show unit 1 = 2 by decide]
    omega
  rw [bias,h,show c+(unit k*unit (b-1-k)+unit k/2) =
    (c+unit k/2)+unit k*unit (b-1-k) by ring,Int.add_mul_emod_self_left]

end Full77.Pack
