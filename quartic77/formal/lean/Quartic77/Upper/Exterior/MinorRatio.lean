import Quartic77.Upper.Exterior.MinorWeight

/-!
# Dividing the radical differences by the gap

This step only requires positivity of W along the minor arc,
and that the wall lies strictly inside one open quadrant.
-/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F s R : ℝ} {j : Bool}

def U (j : Bool) (s : ℝ) := -sign j*wallU s
def W (j : Bool) (s : ℝ) := -sign j*wallW s

def signal (j : Bool) (R F s : ℝ) :=
  tame R s + sign j*Q' s/(delta*Q s^2)*
  (H₂ (Q s)/(U j s+uAbs F (Q s)) + H₁ (Q s)/(W j s+wAbs F (Q s)))

structure Valid (j : Bool) (F s : ℝ) : Prop where
  dom : ok s
  u : 0 < U j s
  w : 0 < W j s
  wr : 0 ≤ rad false F (Q s)
  depth : gap F s ≤ 0

theorem usq (j : Bool) (s : ℝ) : delta*(U j s)^2=q*(1-Q s)-1+K s := by
  have ht : U j s ^ 2 = wallU s ^ 2 := by cases j <;> simp [U,sign]
  rw [ht]
  change (q-p)*wallU s^2=q*(1-(1-wallU s^2-wallW s^2))-1+(1-p*wallU s^2-q*wallW s^2)
  ring

theorem wsq (j : Bool) (s : ℝ) : delta*(W j s)^2=1-p+p*Q s-K s := by
  have ht : W j s ^ 2 = wallW s ^ 2 := by cases j <;> simp [W,sign]
  rw [ht]
  change (q-p)*wallW s^2=1-p+p*(1-wallU s^2-wallW s^2)-(1-p*wallU s^2-q*wallW s^2)
  ring

theorem Valid.ur (v : Valid j F s) : 0 ≤ rad true F (Q s) := by
  have h := v.depth
  change K s+kAt F (Q s) ≤ 0 at h
  apply div_nonneg _ delta_pos.le
  linarith only [usq j s,h,mul_nonneg delta_pos.le (sq_nonneg (U j s))]

theorem Valid.du (v : Valid j F s) :
    delta*(uAbs F (Q s)^2-U j s^2) = -gap F s := by
  have h : uAbs F (Q s)^2=(q*(1-Q s)-1-k F s)/delta := Real.sq_sqrt v.ur
  rw [mul_sub,h,mul_div_cancel₀ _ delta_pos.ne',usq,gap]
  ring

theorem Valid.dw (v : Valid j F s) :
    delta*(wAbs F (Q s)^2-W j s^2) = gap F s := by
  have h : wAbs F (Q s)^2=(1-p+p*Q s+k F s)/delta := Real.sq_sqrt v.wr
  rw [mul_sub,h,mul_div_cancel₀ _ delta_pos.ne',wsq,gap]
  ring

theorem Valid.uplus (v : Valid j F s) : 0 < U j s+uAbs F (Q s) :=
  add_pos_of_pos_of_nonneg v.u (Real.sqrt_nonneg _)
theorem Valid.wplus (v : Valid j F s) : 0 < W j s+wAbs F (Q s) :=
  add_pos_of_pos_of_nonneg v.w (Real.sqrt_nonneg _)

theorem Valid.diffU (v : Valid j F s) :
    uAbs F (Q s)-U j s = -gap F s/(delta*(U j s+uAbs F (Q s))) := by
  apply (eq_div_iff (mul_pos delta_pos v.uplus).ne').mpr
  linarith only [v.du]

theorem Valid.diffW (v : Valid j F s) :
    W j s-wAbs F (Q s) = -gap F s/(delta*(W j s+wAbs F (Q s))) := by
  apply (eq_div_iff (mul_pos delta_pos v.wplus).ne').mpr
  linarith only [v.dw]

private theorem signs_eq (j : Bool) (s : ℝ) :
    wallU s= -sign j*U j s ∧ wallW s= -sign j*W j s := by
  cases j <;> simp [sign,U,W]

theorem Valid.flux (v : Valid j F s) :
    sign j*endflux F (Q s)-weight F s*loss s =
    sign j/(Q s^2*k F s)*
      (H₂ (Q s)*(uAbs F (Q s)-U j s) + H₁ (Q s)*(W j s-wAbs F (Q s))) := by
  unfold endflux loss uD wD
  rw [weight_eq v.dom F,(signs_eq j s).1,(signs_eq j s).2]
  change sign j*(H₂ (Q s)*uAbs F (Q s)/(Q s^2*k F s) - H₁ (Q s)*wAbs F (Q s)/(Q s^2*k F s)) -
    -K s/k F s*((H₂ (Q s)*(-sign j*U j s)-H₁ (Q s)*(-sign j*W j s))/(Q s^2*K s)) = _
  field_simp [v.dom.1.ne',v.dom.2.ne,(k_pos F s).ne']
  ring

theorem Valid.der (v : Valid j F s) (R : ℝ) :
    HasDerivAt (value j R F) ((weight F s-1)*signal j R F s) s := by
  apply (value_der v.dom j R F).congr_deriv
  rw [v.flux,v.diffU,v.diffW,gap_eq v.dom F,signal]
  field_simp [v.dom.1.ne',delta_pos.ne',v.uplus.ne',v.wplus.ne',(k_pos F s).ne']

end
end Lower77.Wall
