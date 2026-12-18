import Quartic77.Concrete

/-!
# A fixed-precision enclosure for the ellipse moments

The state stores the power and moment on a common grid of step 1/S.
Both are rounded down at every step. The uniform error bound is linear
in the number of steps even when the limiting input is one.
-/

namespace Quartic77.Concrete.Grid

def step (S k v j : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  let b := a.1 * v
  (b/S, (b + 2*j*k*a.2)/(S*(2*j+1)))

def state (S k v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S,S)
  | n+1 => step S k v (n+1) (state S k v n)

def val (S a : ℕ) : ℚ := (a:ℚ) / (S:ℚ)

structure Approx (x y e : ℚ) : Prop where
  nonneg : 0 ≤ y
  le : y ≤ x
  one : x ≤ 1
  err : x ≤ y + e

theorem Approx.mul {x y a b d e : ℚ} (hx : Approx x a d) (hy : Approx y b e) :
    Approx (x*y) (a*b) (d+e) := by
  have h₁ : x*(y-b) ≤ y-b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.one (sub_nonneg.mpr hy.le)
  have h₂ : (x-a)*b ≤ x-a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy.le.trans hy.one) (sub_nonneg.mpr hx.le)
  exact ⟨mul_nonneg hx.nonneg hy.nonneg, mul_le_mul hx.le hy.le hy.nonneg (hx.nonneg.trans hx.le),
    (mul_le_mul hx.one hy.one (hy.nonneg.trans hy.le) zero_le_one).trans_eq (one_mul _),
    by linarith only [h₁, h₂, hx.err, hy.err]⟩

theorem Approx.mix {x y a b e t : ℚ} (hx : Approx x a e) (hy : Approx y b e)
    (ht : 0 ≤ t) : Approx ((x+t*y)/(t+1)) ((a+t*b)/(t+1)) e := by
  have hp : 0 < t+1 := by linarith
  refine ⟨div_nonneg (add_nonneg hx.nonneg (mul_nonneg ht hy.nonneg)) hp.le,
    (div_le_div_iff_of_pos_right hp).mpr (add_le_add hx.le (mul_le_mul_of_nonneg_left hy.le ht)),
    (div_le_one hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · linarith only [hx.one, mul_le_mul_of_nonneg_left hy.one ht]
  · rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hx.err, mul_le_mul_of_nonneg_left hy.err ht]

private theorem floor_est (a b : ℕ) (hb : 0 < b) :
    (↑(a/b):ℚ) ≤ (a:ℚ)/b ∧ (a:ℚ)/b ≤ (↑(a/b):ℚ)+1 := by
  have hp : (0:ℚ) < b := Nat.cast_pos.mpr hb
  have hh : (a % b : ℕ) + b*(a/b) = a := Nat.mod_add_div a b
  have he : (↑(a%b):ℚ) + b*(↑(a/b):ℚ) = a := by exact_mod_cast hh
  have hu : (↑(a%b):ℚ) ≤ b := Nat.cast_le.mpr (Nat.mod_lt _ hb).le
  constructor
  · rw [le_div_iff₀ hp]
    linarith only [he, Nat.cast_nonneg (α := ℚ) (a%b)]
  · rw [div_le_iff₀ hp]
    linarith only [he, hu]

theorem Approx.round {S : ℕ} {x e : ℚ} (hs : 0 < S) {a b : ℕ} (hb : 0 < b)
    (hx : Approx x ((a:ℚ)/b/S) e) :
    Approx x (val S (a/b)) (e+1/S) := by
  have hp : (0:ℚ) < S := Nat.cast_pos.mpr hs
  obtain ⟨hl,hu⟩ := floor_est a b hb
  have ha := (div_le_div_iff_of_pos_right hp).mpr hu
  rw [add_div] at ha
  unfold val
  exact ⟨by positivity, ((div_le_div_iff_of_pos_right hp).mpr hl).trans hx.le, hx.one,
    by linarith only [ha,hx.err]⟩

theorem state_est {k v : ℚ} {S K V : ℕ} (hs : 0 < S)
    (hk : Approx k (val S K) (1/S)) (hv : Approx v (val S V) (1/S)) (n : ℕ) :
    Approx (v^n) (val S (state S K V n).1) (2*n/S) ∧
    Approx (moment k v n) (val S (state S K V n).2) (2*n/S) := by
  have hm : (S:ℚ) ≠ 0 := (Nat.cast_pos.mpr hs : (0:ℚ)<S).ne'
  induction n with
  | zero =>
    simp only [state, moment, pow_zero, val, div_self hm, Nat.cast_zero, mul_zero, zero_div]
    exact ⟨⟨zero_le_one,le_rfl,le_rfl,by simp⟩, ⟨zero_le_one,le_rfl,le_rfl,by simp⟩⟩
  | succ n ih =>
    let a := state S K V n
    let j := n+1
    have h₁ : Approx (v^j) (((↑(a.1*V)):ℚ)/S/S) (2*n/S+1/S) := by
      convert ih.1.mul hv using 1
      · exact pow_succ v n
      · dsimp only [val,a]
        push_cast
        ring
    have h₂ := h₁.mix (ih.2.mul hk) (t := 2*(j:ℚ)) (by positivity)
    have h₃ : Approx (moment k v j)
        ((↑(a.1*V + 2*j*K*a.2):ℚ) / (↑(S*(2*j+1)):ℚ) / S) (2*n/S+1/S) := by
      convert h₂ using 1
      · dsimp only [j, moment]
        ring
      · dsimp only [val,a]
        push_cast
        field_simp
    have he : (2*(n:ℚ)/S+1/S)+1/S = 2*(j:ℚ)/S := by
      dsimp only [j]
      push_cast
      ring
    have hb : 0 < S*(2*j+1) := by positivity
    have hr := h₁.round hs hs
    have hu := h₃.round hs hb
    rw [he] at hr hu
    exact ⟨hr,hu⟩

end Quartic77.Concrete.Grid
