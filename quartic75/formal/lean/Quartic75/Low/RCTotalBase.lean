import Quartic75.Low.RCFormulaBase
import Quartic75.Low.RCBox

/-!
# Enclosing the ellipse moments and converting the final interval

The companion moment uses the endpoint power shared by the two
axes. The signed comparison uses integer products so it needs no
rounding after subtraction.
-/
namespace EllipseRef
open Quartic75
set_option autoImplicit false

def moment2Box (m c r value finish : Box) : Box :=
  (r*finish + Box.num 2*m*c*value) / (Box.num 2*m + Box.num 1)

theorem moment2Within {m c r value finish : Box} {C R : ℝ}
    (hm : Within m Chart.m) (hc : Within c C) (hr : Within r R)
    (hv : Within value (moment C R)) (hf : Within finish (R^(Chart.m-1:ℝ)))
    (hp : 0 < (Box.num 2*m + Box.num 1).lo) :
    Within (moment2Box m c r value finish) (moment2 C R) := by
  have htwo : Within (Box.num 2) 2 := by
    simpa only [Int.cast_ofNat] using Within.num 2
  have ht := htwo.mul hm
  exact ((hr.mul hf).add ((ht.mul hc).mul hv)).div (ht.add Within.one) hp

def polyBox (c0 c1 c3 c5 x : Box) : Box :=
  c0 + c1*x + c3*(x*(x*x)) + c5*(x*((x*x)*(x*x)))

theorem polyWithin {c0 c1 c3 c5 x : Box} {X : ℝ}
    (h0 : Within c0 (Data.t0:ℝ)) (h1 : Within c1 (Data.t1:ℝ))
    (h3 : Within c3 (Data.t3:ℝ)) (h5 : Within c5 (Data.t5:ℝ))
    (hx : Within x X) :
    Within (polyBox c0 c1 c3 c5 x) (Aux.T X) := by
  rw [Aux.T, show X^3 = X*(X*X) by ring, show X^5 = X*((X*X)*(X*X)) by ring]
  have hxx := hx.mul hx
  exact ((h0.add (h1.mul hx)).add (h3.mul (hx.mul hxx))).add
    (h5.mul (hx.mul (hxx.mul hxx)))

theorem Within.strict_bounds {b : Box} {x : ℝ} (hx : Within b x)
    {l u d : ℤ} (hd : 0 < d)
    (hl : l*S < b.lo*d) (hu : b.hi*d < u*S) :
    (l:ℝ)/(d:ℝ) < x ∧ x < (u:ℝ)/(d:ℝ) := by
  have hd' : (0:ℝ) < d := Int.cast_pos.mpr hd
  have hl' : (l:ℝ)*S < (b.lo:ℝ)*d := by exact_mod_cast hl
  have hu' : (b.hi:ℝ)*d < (u:ℝ)*S := by exact_mod_cast hu
  have he : (S:ℝ)*x*d = (x*d)*S := by ring
  constructor
  · rw [div_lt_iff₀ hd', ← mul_lt_mul_iff_left₀ S_pos, ← he]
    exact hl'.trans_le (mul_le_mul_of_nonneg_right hx.1 hd'.le)
  · rw [lt_div_iff₀ hd', ← mul_lt_mul_iff_left₀ S_pos, ← he]
    exact (mul_le_mul_of_nonneg_right hx.2 hd'.le).trans_lt hu'

def referenceOK (b : Box) : Prop :=
  (-101)*S < b.lo*10^16002 ∧ b.hi*10^16002 < (-99)*S
deriving Decidable

theorem reference_of_check {b : Box} (h : Within b reference) (ok : referenceOK b) :
    -101/10^16002 < reference ∧ reference < -99/10^16002 := by
  have hh := h.strict_bounds (show 0 < (10:ℤ)^16002 by positivity) ok.1 ok.2
  simpa only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat] using hh

end EllipseRef
