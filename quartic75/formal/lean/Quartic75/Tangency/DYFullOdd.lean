import Quartic75.Tangency.DYResult
import Quartic75.ChebFull

/-!
# The twelve odd coefficients in the full-oval polynomial

We compare the algebraic chord expressions to the odd coefficients
of the shifted polynomial `T₁₆(x-1)`. We use the enclosures for
`10^386 a^k raw k` and a single rescaled denominator, so that the
dyadic arithmetic does not round `a^k` before multiplying by the
large normalization factor.
-/

namespace Quartic75.FullOdd
noncomputable section

open Dyadic Dyadic.Jets Dyadic.Contact

set_option maxRecDepth 12000
set_option exponentiation.threshold 512

def target : Fin 12 → ℝ :=
  ![-256, -182784, -8599552, -72765440, -157515776, -97976320,
    -16515072, -524288, 0, 0, 0, 0]

def normalized (i : Fin 12) : ℝ :=
  (-1 : ℝ)^i.val * (2*(i.val : ℝ)+3) * Dyadic.Result.raw (2*i.val+3) *
    Cheb.ordinary^(2*i.val+1) / (4*Cheb.normalScale Cheb.ordinary)

private def unit := divide (8192*10^32-1) (num 6992517016450179702994941171469148800)
private def den :=
  prod (factor (10^386) 18 f_ordinaryScale (by decide +kernel)) unit
private def invDen := invert den (by decide +kernel)

private theorem den_eq : den.val xi =
    (10:ℝ)^386 * Cheb.ordinary^2 * (4*Cheb.normalScale Cheb.ordinary) := by
  have h : unit.val xi = (69925.17016450179702994941171469148800 : ℝ)/8192 := by
    change (↑(6992517016450179702994941171469148800:ℤ):ℝ) /
      (↑((↑(8192*10^32-1:ℕ):ℤ)+1):ℝ) = _
    norm_num
  change (↑(10^386:ℕ):ℝ) * Cheb.ordinary^18 * unit.val xi = _
  rw [h, Nat.cast_pow, Nat.cast_ofNat, Cheb.normalScale]
  ring

private def deviation {b : Box} (x : V b) (i : ℕ) (z : ℤ) :=
  plus (prod (prod (num ((-1:ℤ)^i * (2*(i:ℤ)+3))) x) invDen) (num (-z))

private def small {b : Box} (_ : V b) : Prop :=
  10^19 * b.hi ≤ Dyadic.S
deriving Decidable

private theorem small_sound {b : Box} (x : V b) (h : small x) :
    x.val xi ≤ 1/10^19 := by
  have hi := (x.ok xi xi_within).2
  unfold small at h
  have hm : (10:ℝ)^19 * (b.hi:ℝ) ≤ (Dyadic.S:ℝ) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ Dyadic.S_pos
  linarith only [hi,hm]

private theorem bound {b : Box} (x : V b) (i : Fin 12) (z : ℤ)
    (hx : x.val xi = Dyadic.Result.d (2*i.val+3)) (hz : (z:ℝ) = target i)
    (h : small (absolute (deviation x i.val z))) :
    |normalized i - target i| ≤ 1/10^19 := by
  have hdev : (deviation x i.val z).val xi = normalized i - target i := by
    change (↑((-1:ℤ)^i.val * (2*(i.val:ℤ)+3)):ℝ) * x.val xi *
        (den.val xi)⁻¹ + (↑(-z):ℝ) = _
    push_cast
    rw [hx, hz, den_eq]
    unfold Dyadic.Result.d normalized
    change _ * ((10:ℝ)^386 * Cheb.ordinary^(2*i.val+3) * _) * _ + _ = _
    rw [show Cheb.ordinary^(2*i.val+3) = Cheb.ordinary^(2*i.val+1)*Cheb.ordinary^2
        by rw [← pow_add]]
    have ha : 0 < Cheb.ordinary := lt_trans (by positivity) Cheb.ordinary_bounds.1
    have hs : 0 < Cheb.normalScale Cheb.ordinary :=
      lt_trans (by positivity) (Cheb.normalScale_lower Cheb.ordinary_bounds.1)
    field_simp
    ring
  rw [← hdev]
  exact small_sound _ h

/-- The comparison holds for the fixed algebraic coefficients with no
assumptions on any Taylor series or quadrature. -/
theorem error (i : Fin 12) : |normalized i - target i| ≤ 1/10^19 := by
  fin_cases i
  · exact bound d3 0 (-256) Dyadic.Result.scale3 (by norm_num [target]) (by decide +kernel)
  · exact bound d5 1 (-182784) Dyadic.Result.scale5 (by norm_num [target]) (by decide +kernel)
  · exact bound d7 2 (-8599552) Dyadic.Result.scale7 (by norm_num; rfl) (by decide +kernel)
  · exact bound d9 3 (-72765440) Dyadic.Result.scale9 (by norm_num; rfl) (by decide +kernel)
  · exact bound d11 4 (-157515776) Dyadic.Result.scale11 (by norm_num; rfl) (by decide +kernel)
  · exact bound d13 5 (-97976320) Dyadic.Result.scale13 (by norm_num; rfl) (by decide +kernel)
  · exact bound d15 6 (-16515072) Dyadic.Result.scale15 (by norm_num; rfl) (by decide +kernel)
  · exact bound d17 7 (-524288) Dyadic.Result.scale17 (by norm_num; rfl) (by decide +kernel)
  · exact bound d19 8 (0) Dyadic.Result.scale19 (by norm_num; rfl) (by decide +kernel)
  · exact bound d21 9 (0) Dyadic.Result.scale21 (by norm_num; rfl) (by decide +kernel)
  · exact bound d23 10 (0) Dyadic.Result.scale23 (by norm_num; rfl) (by decide +kernel)
  · exact bound d25 11 (0) Dyadic.Result.scale25 (by norm_num; rfl) (by decide +kernel)


end
end Quartic75.FullOdd
