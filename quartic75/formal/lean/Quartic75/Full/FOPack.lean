import Quartic75.Full.FOPackBits

/-!
# Rounding all coefficients in a signed Kronecker encoding

The bias makes each block nonnegative. Its large term is a multiple
of the rounding scale. Thus the mask extracts exactly the remainders
of the coefficients after adding the half-scale rounding term.
-/
namespace Full75.Pack
open MidChord.Poly
set_option autoImplicit false

def digit (k : ℕ) (c : ℤ) := (c + unit k/2) / unit k
def rounded (k : ℕ) (p : P) := p.map (digit k)
def lowBits (b k n : ℕ) (z : ℤ) : ℤ :=
  let q := ones b n
  ((z+q*bias b k).toNat &&& (q*(unit k-1)).toNat : ℕ)

def round (b k n : ℕ) (z : ℤ) : ℤ :=
  (z + ones b n*(unit k/2) - lowBits b k n z) / unit k

theorem length_rounded (k : ℕ) (p : P) : (rounded k p).length = p.length := List.length_map ..

theorem digit_zero (k : ℕ) : digit k 0 = 0 := by
  have h := unit_pos k
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private def Split (b k n : ℕ) (z w : ℤ) : Prop :=
  0 ≤ z + ones b n*bias b k ∧
  z + ones b n*(unit k/2) - lowBits b k n z = w*unit k

private theorem Split.succ {b k n : ℕ} {z w c : ℤ} (h : Split b k n z w)
    (hk : k+1 < b) (hc : 4*|c| < unit b) :
    Split b k (n+1) (c + unit b*z) (digit k c + unit b*w) := by
  have hb : 0 < b := by omega
  have hs := unit_pos k
  have hz : c+unit b*z+ones b (n+1)*bias b k =
      unit b*(z+ones b n*bias b k)+(c+bias b k) := by rw [ones_succ hb]; ring
  have hm : ones b (n+1)*(unit k-1) = unit b*(ones b n*(unit k-1))+(unit k-1) := by
    rw [ones_succ hb]; ring
  have hh := bias_room hk hc
  have hl : lowBits b k (n+1) (c + unit b*z) =
      unit b*lowBits b k n z+(c+unit k/2)%unit k := by
    unfold lowBits
    dsimp only
    rw [hz,hm,mask_step hh.1 hh.2 h.1 (mul_nonneg (ones_nn b n) (by omega))
      (by have := unit_room hk; omega),bias_rem hk]
  unfold Split
  refine ⟨?_,?_⟩
  · rw [hz]
    exact add_nonneg (mul_nonneg (unit_pos b).le h.1) hh.1
  · rw [hl,ones_succ hb]
    unfold digit
    linear_combination unit b * h.2 - Int.ediv_mul_add_emod (c+unit k/2) (unit k)

private theorem split_code (b k n : ℕ) (p : P) (hk : k+1 < b) (hp : 4*wt p < unit b)
    (hn : p.length ≤ n) : Split b k n (atZ p (unit b)) (atZ (rounded k p) (unit b)) := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst p
    simp [Split,lowBits,ones_zero,atZ,rounded]
  | succ n ih =>
    cases p with
    | nil =>
      have hh := (ih [] hp (Nat.zero_le n)).succ (c:=0) hk (by simpa using unit_pos b)
      simpa only [atZ,rounded,List.map_nil,digit_zero,mul_zero,add_zero] using hh
    | cons c p =>
      rw [wt_cons] at hp
      have hq : 4 * wt p < unit b := by linarith only [hp,abs_nonneg c]
      have hc : 4 * |c| < unit b := by linarith only [hp,wt_nn p]
      exact (ih p hq (Nat.le_of_succ_le_succ hn)).succ hk hc

theorem round_eq_pad (b k n : ℕ) (p : P) (hk : k+1 < b) (hp : 4*wt p < unit b)
    (hn : p.length ≤ n) : round b k n (atZ p (unit b)) = atZ (rounded k p) (unit b) := by
  rw [round,(split_code b k n p hk hp hn).2,Int.mul_ediv_cancel _ (unit_pos k).ne']

theorem round_eq (b k : ℕ) (p : P) (hk : k+1 < b) (hp : 4*wt p < unit b) :
    round b k p.length (atZ p (unit b)) = atZ (rounded k p) (unit b) :=
  round_eq_pad b k _ p hk hp le_rfl

end Full75.Pack
