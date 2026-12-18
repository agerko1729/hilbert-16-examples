import Quartic77.Upper.Chord.WGeometry

/-! # The curvature radius on the extended wall segment -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

variable {x : ℝ}
def curvature : Box :=
  (Box.times (kn^2) (Word.Rx.boxes boxes)).plus
  (Box.times (5578*10^36)
    ((Word.D.boxes boxes).prod (Box.ofData [[0,(3125*10^375)]])))

theorem curvature_ok (h : Near x wall) :
    curvature.Within (u x) 0
      (10^36*(κ^2*Rx x wall+5578*D x wall*(x-ξ))) := by
  have e (w : Word) := Word.sound h.1 h.2 (inputs_ok x wall) w
  have hk := Box.ofData_ok [[0,(3125*10^375)]] (u x) (v wall)
  have ht : Bi.eval [[0,(3125*10^375)]] (u x) (v wall)/(M:ℝ) = x-ξ := by
    simp only [Bi.eval,Tangency.IntPoly.eval,Int.cast_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      Mval,u,ξ,Contact.xi]
    ring
  rw [ht] at hk
  have hd := ((e .Rx).times (kn^2)).plus (((e .D).prod hk h.1 h.2).times (5578*10^36))
  change curvature.Within _ _ ((↑(kn^2):ℝ)*Rx x wall +
    (↑(5578*10^36:ℤ):ℝ)*(real Word.D x wall*(x-ξ))) at hd
  rw [wordD,v_wall] at hd
  convert hd using 1
  unfold κ
  push_cast
  ring


def coeff := first curvature.data

theorem tail_bound : 5*Row.weight 1 coeff.tail ≤ 10^416 := by decide +kernel
theorem head_bound : |coeff.headD 0| + curvature.err ≤ 10^404 := by decide +kernel

private theorem split (p : List ℤ) (a : ℝ) :
    Tangency.IntPoly.eval p a =
      (p.headD 0:ℤ) + a*Tangency.IntPoly.eval p.tail a := by
  cases p <;> simp [Tangency.IntPoly.eval]

theorem slope_error (h : |x-ξ| ≤ rad) :
    |κ^2*Fx x wall + 2*(x-ξ)| ≤ |x-ξ|/40 + 1/10^12 := by
  have hd := (patch_wall h).near
  have hc := curvature_ok hd
  rw [Box.Within,on_wall] at hc
  have ht := Row.weight_bound coeff.tail 1 (by norm_num) (by simpa using hd.1)
  have h₁ : (5:ℝ)*(Row.weight 1 coeff.tail:ℤ) ≤ 10^416 := by exact_mod_cast tail_bound
  have h₂ : |(↑(coeff.headD 0):ℝ)| + (curvature.err:ℝ) ≤ 10^404 := by exact_mod_cast head_bound
  have heval : |Tangency.IntPoly.eval coeff (u x)| + (curvature.err:ℝ) ≤
      10^404 + 10^416 * (32*|x-ξ|/5) := by
    rw [split]
    have hv := abs_add_le (↑(coeff.headD 0):ℝ) (u x*Tangency.IntPoly.eval coeff.tail (u x))
    rw [abs_mul,show |u x|=32*|x-ξ| from (by change |32*(x-ξ)| = _; rw [abs_mul]; norm_num)] at hv
    have hg := mul_le_mul_of_nonneg_left (show |Tangency.IntPoly.eval coeff.tail (u x)| ≤ 10^416/5
      by linarith only [ht,h₁]) (abs_nonneg (x-ξ))
    linarith only [h₂,hv,hg]
  have hd' := hd.chart.2.2.1
  have hn : D x wall ≠ 0 := ne_of_gt (by linarith)
  let V := κ^2*Fx x wall + 2*(x-ξ)
  have he : 10^36 * (κ^2*Rx x wall+5578*D x wall*(x-ξ)) =
      10^36*(2789*D x wall)*V := by
    unfold V Fx; field_simp; ring
  rw [he,Mval] at hc
  have hb' : |10^380 * (10^36*(2789*D x wall)*V)| ≤ 10^404 + 10^416 * (32*|x-ξ|/5) := by
    have ht' := abs_sub_abs_le_abs_sub (10^380 * (10^36*(2789*D x wall)*V))
      (Tangency.IntPoly.eval (first curvature.data) (u x))
    rw [abs_sub_comm] at ht'
    unfold coeff at heval
    exact (sub_le_iff_le_add'.mp (ht'.trans hc)).trans heval
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^380),
    abs_of_pos (by positivity : 0 < 10^36*(2789*D x wall))] at hb'
  change |V| ≤ _
  have hg := mul_le_mul_of_nonneg_right hd'.le (abs_nonneg V)
  linarith only [hb',hg,abs_nonneg V,abs_nonneg (x-ξ)]

theorem rad_small : rad ≤ 4/100 := by norm_num [rad]

end
end Quartic77.Chord.Wide
