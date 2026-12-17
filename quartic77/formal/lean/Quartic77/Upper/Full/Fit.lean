import Quartic77.Upper.Full.Open
import Quartic75.Flow.LMPair

/-! Products of paired error bounds, with powers of the common large
constant kept symbolic. -/
namespace Whole77
noncomputable section
set_option autoImplicit false

def scale (n : ℕ) := 1/G^n
theorem scale_pos (n : ℕ) : 0 < scale n := one_div_pos.mpr (pow_pos G_pos n)
theorem scale_anti {n m : ℕ} (h : n ≤ m) : scale m ≤ scale n :=
  one_div_le_one_div_of_le (pow_pos G_pos n) (G_mono h)
theorem scale_prod (n m : ℕ) : scale n*scale m = scale (n+m) := by
  rw [scale,scale,scale,pow_add,one_div_mul_one_div]
theorem shrink {m n k : ℕ} (h : m+n ≤ k) : G^m*scale k ≤ scale n := by
  rw [scale,scale,mul_one_div,div_le_div_iff₀ (pow_pos G_pos _) (pow_pos G_pos _),one_mul,←pow_add]
  exact G_mono h
theorem shrink_eps {m n : ℕ} (h : m+n ≤ 2500) : G^m*eps ≤ scale n := by
  rw [eps_eq];exact shrink h
theorem scale_one (n : ℕ) : scale n ≤ 1 := by simpa only [scale,pow_zero,div_one] using scale_anti (Nat.zero_le n)
theorem G_huge : (10:ℝ)^20 ≤ G := G_ge 20 (by decide)
theorem Ge (n : ℕ) : 1 ≤ G^n := one_le_pow₀ G_one
theorem scale_tiny {n : ℕ} (h : 1 ≤ n) : scale n ≤ 1/10^20 := by
  exact (scale_anti h).trans (one_div_le_one_div_of_le (by norm_num) (by simpa only [pow_one] using G_huge))

def gap : ℝ := scale 1700
theorem gap_pos : 0 < gap := scale_pos 1700
theorem gap_le : gap ≤ 1 := scale_one _

structure Fit (n : ℕ) (x y : ℝ) : Prop where
  bd : Cap75.PairBound gap (G^n) x y

namespace Fit
variable {n m k : ℕ} {x y z u : ℝ}

theorem mono (h : Fit n x y) (hh : n ≤ m) : Fit m x y := ⟨h.bd.mono gap_pos.le (G_mono hh)⟩
theorem same (h : |x| ≤ 10^20) : Fit 1 x x :=
  ⟨Cap75.PairBound.equal gap_pos.le (h.trans (by simpa only [pow_one] using G_huge))⟩
theorem unit (h : |x| ≤ 1) : Fit 0 x x := ⟨Cap75.PairBound.equal gap_pos.le (by simpa using h)⟩
theorem zero : Fit 0 0 0 := unit (by norm_num)
theorem one : Fit 0 1 1 := unit (by norm_num)
theorem two : Fit 1 2 2 := same (by norm_num)
theorem five : Fit 1 5 5 := same (by norm_num)
theorem from_zero (h : |x| ≤ gap) : Fit 0 x 0 := by
  refine ⟨?_⟩
  rw [pow_zero]
  exact ⟨h.trans gap_le,by norm_num,by simpa only [sub_zero,one_mul] using h⟩
theorem ep : Fit 0 eps 0 := by
  apply from_zero
  rw [abs_of_pos eps_pos,eps_eq]
  exact scale_anti (by decide : 1700 ≤ 2500)
theorem neg (h : Fit n x y) : Fit n (-x) (-y) := ⟨h.bd.neg⟩

private theorem add_cost (m n : ℕ) : G^m+G^n ≤ G^(max m n+1) := by
  have he := G_step (show (2:ℝ) ≤ G by linarith only [G_ten]) (max m n)
  linarith only [G_mono (le_max_left m n),G_mono (le_max_right m n),he]

theorem add (h : Fit m x y) (g : Fit n z u) : Fit (max m n+1) (x+z) (y+u) :=
  ⟨(h.bd.add g.bd).mono gap_pos.le (add_cost _ _)⟩
theorem sub (h : Fit m x y) (g : Fit n z u) : Fit (max m n+1) (x-z) (y-u) :=
  ⟨(h.bd.sub g.bd).mono gap_pos.le (add_cost _ _)⟩
theorem mul (h : Fit m x y) (g : Fit n z u) : Fit (m+n+1) (x*z) (y*u) := by
  refine ⟨(h.bd.mul g.bd).mono gap_pos.le ?_⟩
  rw [mul_assoc,←pow_add]
  exact G_step (by linarith only [G_ten]) _
theorem sq (h : Fit n x y) : Fit (n+n+1) (x^2) (y^2) := by rw [pow_two,pow_two];exact h.mul h

theorem inv (h : Fit n x y) (hx : 1/G ≤ x) (hy : 1/G ≤ y) : Fit (n+3) x⁻¹ y⁻¹ := by
  refine ⟨(h.bd.inv gap_pos.le G_pos hx hy).mono gap_pos.le ?_⟩
  have he := add_cost 1 (2+n)
  rw [max_eq_right (by omega : 1 ≤ 2+n),show 2+n+1=n+3 by omega,pow_one,pow_add G 2] at he
  exact he
theorem div (h : Fit m x y) (g : Fit n z u) (hz : 1/G ≤ z) (hu : 1/G ≤ u) :
    Fit (m+(n+3)+1) (x/z) (y/u) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hz hu)

theorem close (h : Fit n x y) (hn : n+k ≤ 1700) : |x-y| ≤ scale k := h.bd.close.trans (shrink hn)

theorem positive (h : Fit n x 1) (hn : n ≤ 1699) : 1/G ≤ x := by
  have ht := h.close (k:=1) (by omega)
  have hs : 1/G ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) G_ten
  rw [scale,pow_one,abs_le] at ht
  linarith only [hs,ht.1]

end Fit
end
end Whole77
