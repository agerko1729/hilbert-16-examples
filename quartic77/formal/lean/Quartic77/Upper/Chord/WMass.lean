import Quartic77.Upper.Chord.WTable
import Quartic77.Upper.Chord.WGeometry

/-! # Weighted interpolation from a rectangular coefficient bound -/
namespace Quartic77.Chord.Wide
open Tangency.IntPoly
noncomputable section
set_option exponentiation.threshold 512

variable {x y z t : ℝ}

private theorem const_le (p : ℤ) (n : ℕ) (h : 1/10^8 ≤ z) :
    |(p:ℝ)| ≤ z^n * (↑(|p| * (10^8)^n:ℤ):ℝ) := by
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 ≤ z*10^8 by linarith only [h]) n
  rw [one_pow,mul_pow,show (10:ℝ)^8=100000000 by norm_num] at hp
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hp (abs_nonneg (p:ℝ))]

private theorem next {n m : ℕ} {a b : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (hw : |x| ≤ z^m) (ha : |a| ≤ z^(n-m)*b) : |x*a| ≤ z^n*b := by
  have hp := pow_pos hz (n-m)
  have hb : 0 ≤ b := (mul_nonneg_iff_of_pos_left hp).mp ((abs_nonneg _).trans ha)
  have h := mul_le_mul hw ha (abs_nonneg _) (pow_nonneg hz.le _)
  rw [←mul_assoc,←pow_add] at h
  rw [abs_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hu (by omega)) hb)

theorem row_est (n : ℕ) (p : List ℤ) (hl : 1/10^8 ≤ z) (hu : z ≤ 1) (hx : |x| ≤ z) :
    |eval p x| ≤ z^n * (row n p:ℝ) := by
  induction p generalizing n with
  | nil => simp [row, eval]
  | cons a p ih =>
    rw [row,Int.cast_add,mul_add,eval]
    exact (abs_add_le _ _).trans (add_le_add (const_le a n hl)
      (next (by linarith only [hl]) hu (m:=1) (by simpa using hx) (ih (n-1))))

theorem mass_est (n : ℕ) (p : Bi) (hl : 1/10^8 ≤ z) (hu : z ≤ 1) (hx : |x| ≤ z)
    (hy : |y| ≤ z^2/5) : |p.eval x y| ≤ z^n * (mass n p:ℝ) := by
  have hz : 0 < z := by linarith only [hl]
  have hw : |5*y| ≤ z^2 := by rw [abs_mul];norm_num;linarith only [hy]
  induction p generalizing n with
  | nil => simp [mass, Bi.eval]
  | cons a p ih =>
    rw [mass,Int.cast_add,Int.cast_add,Int.cast_one,Bi.eval]
    have hs := next (n:=n) hz hu hw (ih (n-2))
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5)] at hs
    have hc := (Row.ediv_bounds (mass (n-2) p) 5 (by norm_num)).2
    rw [Int.cast_ofNat] at hc
    have hb := mul_le_mul_of_nonneg_left hc (pow_nonneg hz.le n)
    linarith only [hs,hb,row_est n a hl hu hx,abs_add_le (eval a x) (y*Bi.eval p x y)]

theorem Near.weight (h : Near x y) (hl : 1/10^8 ≤ z) (hu : z ≤ 1) (hx : |u x| ≤ z)
    (hy : |v y| ≤ z^2/5) : (M:ℝ) * |defect x y| ≤ z^20 * budget := by
  have ha := mass_est 20 Wide.residual.data hl hu hx hy
  have hb := const_le Wide.residual.err 20 hl
  have hc := h.residual
  unfold Box.Within at hc
  have hd := abs_sub_abs_le_abs_sub ((M:ℝ) * defect x y)
    (Wide.residual.data.eval (u x) (v y))
  rw [abs_mul,abs_of_pos Mreal,abs_sub_comm] at hd
  rw [budget,Int.cast_add,mul_add]
  linarith only [ha,hb,hc,hd,le_abs_self (Wide.residual.err:ℝ)]

theorem Near.weighted (h : Near x y) (hl : 9/10^9 ≤ t) (hu : t ≤ rad)
    (hx : |x-ξ| ≤ t) (hy : |y-wall| ≤ 2*t^2) : |defect x y| ≤ 1000*t^20 := by
  have hz := h.weight (z:=32*t) (by linarith only [hl]) (by unfold rad at hu;linarith only [hu])
    (show |32*(x-ξ)| ≤ _ by rw [abs_mul];norm_num;linarith only [hx])
    (show |v y| ≤ _ by
      have hv : v y = 100*(y-wall) := by rw [v,wall,sub_neg_eq_add]; rfl
      rw [hv,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100)]
      linarith only [hy,sq_nonneg t])
  have ha : (32:ℝ)^20 * budget ≤ 1000*M := by exact_mod_cast budget_le
  have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg (show 0 ≤ t by linarith only [hl]) 20)
  rw [mul_pow] at hz
  apply (mul_le_mul_iff_of_pos_left Mreal).mp
  linarith only [hb,hz]

end
end Quartic77.Chord.Wide
