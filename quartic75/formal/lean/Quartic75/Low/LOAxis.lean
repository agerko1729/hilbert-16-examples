import Quartic75.Low.LOAxisBase

/-! # Derivatives of the implicit coordinates and axis integrands -/

namespace LowChord
open Quartic75 Filter
noncomputable section
set_option autoImplicit false

theorem Z_along (i : Bool) {f s : ℝ → ℝ} {t v w : ℝ}
    (hf : HasDerivAt f v t) (hs : HasDerivAt s w t) :
    HasDerivAt (fun u => Z i (f u) (s u))
      (Z i (f t) (s t) * (2*d i*s t*w+Chart.m*k i (f t) (s t)*v) /
        (C i*Z i (f t) (s t)+Chart.m*k i (f t) (s t))) t := by
  let L := fun u => logZ i (f u) (s u)
  have hd : DifferentiableAt ℝ L t :=
    ((logZ_diff i) (f t,s t)).comp (f:=fun u => (f u,s u)) t
      (hf.differentiableAt.prodMk hs.differentiableAt)
  have hz : HasDerivAt (fun u => Z i (f u) (s u)) (Z i (f t) (s t)*deriv L t) t :=
    hd.hasDerivAt.exp
  have hk : HasDerivAt (fun u => k i (f u) (s u))
      (k i (f t) (s t)*(Chart.m*(v-deriv L t))) t :=
    ((hf.sub hd.hasDerivAt).const_mul Chart.m).exp
  have hr := (((hs.pow 2).const_mul (d i)).const_add (C i-1)).congr_of_eventuallyEq
    (Eventually.of_forall (fun u => conic i (f u) (s u)))
  have he := ((hz.const_mul (C i)).sub hk).unique hr
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  apply hz.congr_deriv
  apply (eq_div_iff (den_pos i _ _).ne').mpr
  linear_combination Z i (f t) (s t)*he

theorem Zs_der (i : Bool) (F s : ℝ) : HasDerivAt (Z i F)
    (2*d i*s*Z i F s/(C i*Z i F s+Chart.m*k i F s)) s := by
  apply (Z_along i (hasDerivAt_const s F) (hasDerivAt_id' s)).congr_deriv
  ring

theorem ZF_der (i : Bool) (F s : ℝ) : HasDerivAt (fun f => Z i f s)
    (Chart.m*k i F s*Z i F s/(C i*Z i F s+Chart.m*k i F s)) F := by
  apply (Z_along i (hasDerivAt_id' F) (hasDerivAt_const F s)).congr_deriv
  ring

theorem kF_der (i : Bool) (F s : ℝ) : HasDerivAt (fun f => k i f s)
    (C i*(Chart.m*k i F s*Z i F s/(C i*Z i F s+Chart.m*k i F s))) F := by
  apply (((ZF_der i F s).const_mul (C i)).sub_const (C i-1+d i*s^2)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => by linarith only [conic i t s])

theorem PF_der (i : Bool) (F s : ℝ) : HasDerivAt (fun f => P i (Z i f s))
    (weight F*Chart.m*A i F s) F := by
  apply ((P_der i (Z_pos i F s)).comp F (ZF_der i F s)).congr_deriv
  rw [← weight_eq i F s,powers₂ (Z_pos i F s),A]
  field_simp [(Z_pos i F s).ne',(den_pos i F s).ne']

theorem DF_der (i : Bool) (F s : ℝ) :
    HasDerivAt (fun f => D i f s) (Chart.m*(A i F s-D i F s)) F := by
  apply (((PF_der i F s).sub_const (P i (B i s))).div (weight_der F)
    (weight_pos F).ne').congr_deriv
  unfold D
  field_simp [(weight_pos F).ne']

#print axioms PF_der
end
end LowChord

