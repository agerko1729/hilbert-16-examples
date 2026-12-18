import Quartic77.Upper.Chord.WGeometry
import Quartic77.Upper.Chord.Bernstein

/-! # The sign of the wall polynomial on the extended interval -/
namespace Quartic77.Chord.Wide
open Tangency.IntPoly
noncomputable section
set_option exponentiation.threshold 512
set_option maxRecDepth 32768

def mono (c : ℤ) : ℕ → List ℤ
  | 0 => [c]
  | k+1 => 0 :: mono c k

theorem mono_eval (c : ℤ) (k : ℕ) (x : ℝ) : eval (mono c k) x = c*x^k := by
  induction k with
  | zero => simp [mono,eval]
  | succ k ih => rw [mono,eval,ih,Int.cast_zero,pow_succ]; ring

def score := Row.plus (Row.scale (-32^21) row0.tail) (mono (-1000000*M) 20)

set_option maxHeartbeats 0 in
theorem grad_cert : Ray.check 2800 (10^10) (10^10) score := by decide +kernel

def grad (x : ℝ) := 32 * eval row0.tail |u x| / (M:ℝ)

theorem grad_eq (x : ℝ) : P x wall = (x-ξ)*grad x := by
  have hh : Row.squeeze (-1) 1 1 row0.tail = row0.tail := by decide +kernel
  have he := congrArg (fun p => eval p (u x)) hh
  dsimp only at he
  rw [Row.eval_squeeze _ _ _ _ _ (by norm_num)] at he
  simp only [Int.cast_one,Int.cast_neg,one_pow,one_mul,div_one,neg_one_mul] at he
  have ht : eval row0.tail |u x| = eval row0.tail (u x) := by
    rcases le_total 0 (u x) with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,he]
  rw [grad,ht,P,v_wall,on_wall,show first primitive = 0::row0.tail from rfl,eval,Int.cast_zero,
    show u x = 32*(x-ξ) from rfl]
  ring

theorem grad_bound {x t : ℝ} (hl : 99/10^10 ≤ t)
    (hx : 9/10*t ≤ |x-ξ|) (hy : |x-ξ| ≤ rad) : grad x ≤ -1000*t^20 := by
  have hp : 0 < t := by linarith only [hl]
  have hv : |u x| = 32*|x-ξ| := by change |32*(x-ξ)| = _; rw [abs_mul]; norm_num
  have ht := grad_cert.holds (x:=|u x|)
    (by push_cast;rw [hv];linarith only [hl,hx])
    (by push_cast;rw [hv];unfold rad at hy;linarith only [hy])
  rw [score,Row.plus_eval,Row.scale_eval,mono_eval,Int.cast_mul,Int.cast_neg,Int.cast_pow,
    Int.cast_ofNat,Int.cast_neg,Int.cast_ofNat] at ht
  have hw := pow_le_pow_left₀ (show (0:ℝ) ≤ 32*(9/10)*t by positivity)
    (show 32*(9/10)*t ≤ |u x| by rw [hv]; linarith only [hx]) 20
  have hg := mul_le_mul_of_nonneg_left hw Mreal.le
  unfold grad
  rw [div_le_iff₀ Mreal]
  linarith only [ht,hg,mul_nonneg Mreal.le (pow_nonneg hp.le 20)]

end
end Quartic77.Chord.Wide
