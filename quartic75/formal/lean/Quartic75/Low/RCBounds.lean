import Quartic75.Low.RCData
import Quartic75.Medium.MCPoly

/-! # Rounding in the scalar recurrence -/
namespace EllipseRef
open MidChord.Poly (round_one)
set_option autoImplicit false

theorem Spos : 0 < S := by unfold S; positivity
theorem Sp : (0:ℝ) < S := Int.cast_pos.mpr Spos

theorem budget_nn : (0:ℝ) ≤ budget := Int.cast_nonneg (by unfold budget; positivity)

noncomputable section

def val (z : ℤ) : ℝ := z/(S:ℝ)
def guard : ℝ := val guardDigits
theorem guard_nn : 0 ≤ guard := div_nonneg (Int.cast_nonneg (by unfold guardDigits; positivity)) Sp.le

structure Fits (p : Params) (u v x y : ℝ) : Prop where
  u : |val p.u-u| ≤ guard
  v : |val p.v-v| ≤ guard
  x : |val p.x-x| ≤ guard
  y : |val p.y-y| ≤ guard

variable {x y a b c : ℝ}

theorem prod (h : |x| ≤ a) (j : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h j (abs_nonneg _) ((abs_nonneg _).trans h)

theorem plus (h : |x| ≤ a) (j : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h j)

theorem minus (h : |x| ≤ a) (j : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add h j)

private theorem affine {a b : ℤ} {u v : ℝ} (ha : |val a-u| ≤ guard)
    (hb : |val b-v| ≤ guard) (n : ℕ) :
    |val (a-n*b)-(u-(n:ℝ)*v)| ≤ ((n:ℝ)+1)*guard := by
  rw [show val (a-n*b)-(u-(n:ℝ)*v) = (val a-u)-(n:ℝ)*(val b-v) by
    simp only [val,Int.cast_sub,Int.cast_mul,Int.cast_natCast]; ring]
  exact (minus ha (prod (show |(n:ℝ)| ≤ (n:ℝ) by simp) hb)).trans_eq (by ring)

private theorem quotient (n : ℕ) (z : ℤ) :
    |((n:ℝ)+1) * (↑(z/S / ((n:ℤ)+1)):ℝ)-val z| ≤ ((n:ℝ)+1)*2 := by
  have hi := round_one z S Spos
  have hq := round_one (z/S) ((n:ℤ)+1) (by omega)
  rw [Int.cast_add,Int.cast_natCast,Int.cast_one] at hq
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hh := prod (le_of_eq (abs_of_pos hn)) hq
  rw [mul_sub,mul_div_cancel₀ _ hn.ne',abs_sub_comm] at hh
  rw [abs_sub_comm] at hi
  exact ((abs_sub_le _ (↑(z/S):ℝ) _).trans (add_le_add hh hi)).trans
    (by linarith only [Nat.cast_nonneg (α:=ℝ) n])

theorem coeff_error {p : Params} {u v x y : ℝ} (h : Fits p u v x y)
    (s : State) {K : ℝ} (h1 : |(s.cur:ℝ)| ≤ K) (h2 : |(s.prev:ℝ)| ≤ K) :
    |((s.n:ℝ)+1)*(p.coeff s:ℝ) - ((x-(s.n:ℝ)*u)*s.cur+(y-(s.n:ℝ)*v)*s.prev)| ≤
      ((s.n:ℝ)+1)*(2+2*guard*K) := by
  let A := p.x-(s.n:ℤ)*p.u
  let B := p.y-(s.n:ℤ)*p.v
  let K0 := A*s.cur+B*s.prev
  have hA := prod (affine h.x h.u s.n) h1
  have hB := prod (affine h.y h.v s.n) h2
  have he : val K0-((x-(s.n:ℝ)*u)*s.cur+(y-(s.n:ℝ)*v)*s.prev) =
      (val A-(x-(s.n:ℝ)*u))*s.cur + (val B-(y-(s.n:ℝ)*v))*s.prev := by
    simp only [val,K0,Int.cast_add,Int.cast_mul]
    ring
  have hk : |val K0-((x-(s.n:ℝ)*u)*s.cur+(y-(s.n:ℝ)*v)*s.prev)| ≤
      ((s.n:ℝ)+1)*guard*K + ((s.n:ℝ)+1)*guard*K := by
    rw [he]
    exact plus hA hB
  refine ((abs_sub_le _ (val K0) _).trans (add_le_add (quotient s.n K0) hk)).trans_eq ?_
  ring

end
end EllipseRef
