import Quartic77.Macro.LOData
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Antiderivatives for the two axis terms -/

namespace Low77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {z : ℝ}

theorem powers₁ (hz : 0 < z) : z^(Chart.m-1:ℝ) = z^(Chart.m-2:ℝ)*z := by
  rw [show Chart.m-2=Chart.m-1-1 by ring,Real.rpow_sub_one hz.ne' (Chart.m-1),
    div_mul_cancel₀ _ hz.ne']

theorem powers₂ (hz : 0 < z) : z^Chart.m = z^(Chart.m-2:ℝ)*z^2 := by
  rw [Real.rpow_sub hz,Real.rpow_two,div_mul_cancel₀ _ (pow_ne_zero _ hz.ne')]

theorem B_eq (i : Bool) (s : ℝ) : B i s = (C i - 1 + d i * s^2) / C i := by
  have hn := (C_pos i).ne'
  cases i
  · change (Data.p:ℝ) ≠ 0 at hn
    change EllipseRef77.zw s = ((Data.p:ℝ)-1+Quartic77.Fixed.Dyadic.ChordForm.delta*s^2)/(Data.p:ℝ)
    unfold EllipseRef77.zw EllipseRef77.L
    field_simp
  · change (Data.q:ℝ) ≠ 0 at hn
    change EllipseRef77.zu s = ((Data.q:ℝ)-1+ -Quartic77.Fixed.Dyadic.ChordForm.delta*s^2)/(Data.q:ℝ)
    unfold EllipseRef77.zu EllipseRef77.A
    field_simp
    ring

theorem B_der (i : Bool) (s : ℝ) : HasDerivAt (B i) (2*d i*s / C i) s := by
  rw [show B i = (fun s => (C i - 1+d i*s^2)/C i) from funext (B_eq i)]
  apply (((((hasDerivAt_id' s).pow 2).const_mul (d i)).const_add (C i-1)).div_const (C i)).congr_deriv
  ring

theorem B_cont (i : Bool) : Continuous (B i) :=
  continuous_iff_continuousAt.mpr (fun t => (B_der i t).continuousAt)

theorem H_eq (i : Bool) (t : ℝ) :
    H i t = (Chart.m-1)*a i + Chart.m*b i*t + (Chart.m+3/2)*c i*t^2 := by
  cases i <;> rfl

theorem H_cont (i : Bool) : Continuous (H i) := by
  rw [show H i = _ from funext (H_eq i)]
  fun_prop

theorem P_cont (i : Bool) : Continuous (P i) := by
  unfold P
  exact (Real.continuous_rpow_const (by linarith only [Chart.m_bounds.1])).mul (by fun_prop)

theorem P_der (i : Bool) (hz : 0 < z) :
    HasDerivAt (P i) (z^(Chart.m-2:ℝ)*H i z) z := by
  have ht := hasDerivAt_id' z
  have hp := ht.rpow_const (p:=Chart.m-1) (Or.inl hz.ne')
  have ha := (ht.const_mul (b i)).const_add (a i)
  have hb := ((ha.add ((ht.pow 2).const_mul (c i))).add ((ht.pow 2).const_mul (beta i)))
  apply (hp.mul hb).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  rw [show Chart.m-1-1=Chart.m-2 by ring,powers₁ hz,H_eq,beta]
  have hm : Chart.m+1 ≠ 0 := by linarith only [Chart.m_pos]
  field_simp
  ring

end
end Low77
