import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.Basic

/-!
# Checking many signed polynomial coefficients with one integer comparison

Evaluate at a power-of-two radix. If no coefficient can reach half
the radix, offsetting each digit and retaining its low bits checks
all coefficients at once. The no-carry conclusion below also works
for a negative coefficient or a negative Horner tail.
-/
namespace Quartic77.Packed
set_option autoImplicit false

def radix (b : ℕ) := 2^b
def ones (b n : ℕ) := (radix b ^ n-1)/(radix b-1)
def offset (b n t : ℕ) (x : ℤ) := x+(ones b n*t:ℕ)
def Mask (b n t : ℕ) (x : ℤ) : Prop :=
  let y := offset b n t x
  0 ≤ y ∧ y.toNat &&& (ones b n*(2*t-1)) = y.toNat
  deriving Decidable

variable {b n t : ℕ} {a x : ℤ}

private theorem geom (hb : 1 < radix b) (n : ℕ) :
    ones b n = ∑ j ∈ Finset.range n, (radix b)^j := by
  unfold ones
  rw [←geom_sum_mul_of_one_le hb.le n,Nat.mul_div_cancel _ (by omega)]

private theorem step (hb : 1 < radix b) (n : ℕ) :
    ones b (n+1) = 1+radix b*ones b n := by
  rw [geom hb,geom_sum_succ,geom hb,add_comm]

private theorem offset_step (hb : 1 < radix b) (a x : ℤ) :
    offset b (n+1) t (a+radix b*x) = a+t+radix b*offset b n t x := by
  unfold offset
  rw [step hb]
  push_cast
  ring

private theorem and_split {u y : ℕ} (hb : 1 < radix b) (hu : u < radix b)
    (ht : y &&& (ones b (n+1)*u) = y) :
    y % radix b ≤ u ∧ (y / radix b) &&& (ones b n*u) = y / radix b := by
  have he : ones b (n+1)*u = u + radix b*(ones b n*u) := by rw [step hb]; ring
  rw [he] at ht
  have hm := congrArg (fun z => z % radix b) ht
  have hd := congrArg (fun z => z / radix b) ht
  simp only [radix,Nat.and_mod_two_pow] at hm
  simp only [radix,Nat.and_div_two_pow] at hd
  change y % radix b &&& ((u+radix b*(ones b n*u))%radix b) = y % radix b at hm
  change y / radix b &&& ((u+radix b*(ones b n*u))/radix b) = y / radix b at hd
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu] at hm
  rw [Nat.add_mul_div_left u _ (by omega),Nat.div_eq_of_lt hu,zero_add] at hd
  exact ⟨hm ▸ Nat.and_le_right,hd⟩

private theorem separate {B c j : ℤ} (hl : -B < c) (hr : c < B) (he : c = B*j) : j = 0 := by
  have hp : 0 ≤ B := by omega
  rcases lt_trichotomy j 0 with h|h|h
  · have hx := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hp
    rw [←he,mul_neg_one] at hx
    omega
  · exact h
  · have hx := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hp
    rw [←he,mul_one] at hx
    omega

theorem Mask.next (ht : 0 < t) (hb : 2*t ≤ radix b) (ha : |a| + t < (radix b:ℤ))
    (h : Mask b (n+1) t (a+radix b*x)) : |a| ≤ (t:ℤ) ∧ Mask b n t x := by
  have hp : 1 < radix b := by omega
  let y := (offset b (n+1) t (a+radix b*x)).toNat
  let u := y % radix b
  let v := y / radix b
  obtain ⟨hm,hd⟩ := and_split hp (by omega : 2*t-1 < radix b) h.2
  change u ≤ 2*t-1 at hm
  change v &&& (ones b n*(2*t-1)) = v at hd
  have he : (u:ℤ)+(radix b:ℤ)*v = a+t+(radix b:ℤ)*offset b n t x := by
    rw [←Nat.cast_mul,←Nat.cast_add,show u+radix b*v=y from Nat.mod_add_div _ _]
    exact (Int.toNat_of_nonneg h.1).trans (offset_step hp a x)
  have hy : a+(t:ℤ)-u = (radix b:ℤ)*((v:ℤ)-offset b n t x) := by linarith only [he]
  have ha' := le_abs_self a
  have ha'' := neg_le_abs a
  have hz := separate (by omega) (by omega) hy
  have hu : offset b n t x = v := by omega
  rw [hu] at he
  have hw : |a| ≤ (t:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  refine ⟨hw,?_⟩
  unfold Mask
  rw [hu]
  exact ⟨by omega,by simpa using hd⟩

end Quartic77.Packed
