import Quartic77.Macro.LOReference
import Quartic77.Macro.LOAxis
import Quartic77.Macro.LOCut

/-! # Comparing the test against the ellipse on both axes -/

namespace Low77
open Quartic77.Fixed Set MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW delta)
open Cap77.Nominal.Oval (potential)
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

theorem wall_conic (i : Bool) (t : ℝ) : C i * Q t - K t = C i - 1 + d i*(X i t)^2 := by
  change C i * Aux.Q (wallU t) (wallW t) - Aux.K (wallU t) (wallW t) = _
  unfold Aux.Q Aux.K C d X
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true,delta] <;> ring

theorem Good.end_axes (hf : Good F) (i j : Bool) :
    Z i F (X i (x j F)) = Q (x j F) ∧ k i F (X i (x j F)) = K (x j F) :=
  Source.recover (C_pos i) (hf.pos j).1 (hf.pos j).2 (hf.height j) (wall_conic i _)

theorem Good.weight_at (hf : Good F) (j : Bool) :
    (Q (x j F))^Chart.m * K (x j F) = weight F := by
  have he := weight_eq true F (X true (x j F))
  rwa [(hf.end_axes true j).1,(hf.end_axes true j).2] at he

def term (i : Bool) (F : ℝ) := Source.term (H i) F (d i) (C_pos i)

theorem potential_eq (F t : ℝ) : potential F (wallU t) (wallW t) =
    Quartic77.Fixed.Dyadic.ChordForm.primitive (wallU t) (wallW t) - (Data.g:ℝ)*Chart.m/Q t +
      term true F (X true t) - term false F (X false t) := rfl

theorem Ps_der (i : Bool) (F s : ℝ) :
    HasDerivAt (fun s => P i (Z i F s))
      (weight F * (A i F s * (2*d i*s) / k i F s)) s := by
  apply ((P_der i (Z_pos i F s)).comp s (Zs_der i F s)).congr_deriv
  rw [← weight_eq i F s,powers₂ (Z_pos i F s),A]
  field_simp [(Z_pos i F s).ne',(k_pos i F s).ne',(den_pos i F s).ne']

theorem term_weight (i : Bool) (F t : ℝ) :
    weight F * term i F t = t*P i (Z i F t)-(∫ s in 0..t, P i (Z i F s)) := by
  let g := fun s => weight F * (A i F s * (2*d i*s) / k i F s)
  have hg : Continuous g := continuous_const.mul
    (((As_cont i F).mul (by fun_prop)).div (ks_cont i F) (fun s => (k_pos _ _ _).ne'))
  rw [← axis_parts i (Zs_cont i F) hg (fun s _ => Ps_der i F s),term,Source.term,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change weight F * (H i (Z i F s)*(2*d i*s^2) /
    (Z i F s * k i F s * (C i*Z i F s + Chart.m*k i F s))) = s*g s
  unfold g A
  field_simp [(Z_pos i F s).ne',(k_pos i F s).ne',(den_pos i F s).ne']

private theorem adjustment (hq : 0 < Q t) (hk : 0 < K t) :
    adjust t - (Quartic77.Fixed.Dyadic.ChordForm.primitive (wallU t) (wallW t) - (Data.g:ℝ)*Chart.m/Q t) =
      -(Late77.B t)/K t := by
  unfold adjust Late77.B
  change _ - (Quartic77.Fixed.Dyadic.ChordForm.E (Q t) _ _ / (Q t*K t) - _) = _
  field_simp [hq.ne',hk.ne',Chart.m_pos.ne']
  ring

theorem Good.potential_end (hf : Good F) (j : Bool) :
    adjust (x j F) - potential F (wallU (x j F)) (wallW (x j F)) =
      E F (x j F) / weight F := by
  let t := x j F
  have hu := term_weight true F (X true t)
  have hw := term_weight false F (X false t)
  rw [(hf.end_axes true j).1] at hu
  rw [(hf.end_axes false j).1] at hw
  have hb : weight F *
      (adjust t-(Quartic77.Fixed.Dyadic.ChordForm.primitive (wallU t) (wallW t)-(Data.g:ℝ)*Chart.m/Q t)) =
      -(Q t)^Chart.m * Late77.B t := by
    dsimp only [t]
    rw [adjustment (hf.pos j).1 (hf.pos j).2,← hf.weight_at j]
    field_simp [(hf.pos j).2.ne']
  rw [potential_eq,eq_div_iff (weight_pos F).ne',E,← endpoint_core (hf.pos j).1]
  unfold mass
  simp only [t,X,Bool.false_eq_true,if_false,if_true] at hu hw hb ⊢
  linear_combination hb - hu + hw

theorem Good.test_eq (hf : Good F) : test F = diff cut F + diff (E F) F / weight F := by
  rw [test,hf.contacts.test_eq,Center77.Nominal.boundary,sub_sub_cancel,hf.wall_eq]
  unfold diff
  linear_combination hf.potential_end true - hf.potential_end false

theorem E_eq (F t : ℝ) : (E F t - E0 t) / weight F = mass D F t := by
  have he (i : Bool) : (∫ s in 0..X i t, D i F s) =
      ((∫ s in 0..X i t, P i (Z i F s)) - (∫ s in 0..X i t, P i (B i s))) / weight F := by
    have hZ : IntervalIntegrable (fun s => P i (Z i F s)) volume 0 (X i t) :=
      ((P_cont i).comp (Zs_cont i F)).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun s => P i (B i s)) volume 0 (X i t) :=
      ((P_cont i).comp (B_cont i)).intervalIntegrable _ _
    unfold D
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub hZ hB]
  unfold E E0 mass
  rw [he true,he false]
  ring

theorem Good.value (hf : Good F) :
    test F = diff cut F + ref F + shift true F - shift false F + diff (mass D F) F := by
  rw [hf.test_eq]
  have he := reference_eq F
  unfold diff at he ⊢
  linear_combination he + E_eq F (x true F) - E_eq F (x false F)

end
end Low77
