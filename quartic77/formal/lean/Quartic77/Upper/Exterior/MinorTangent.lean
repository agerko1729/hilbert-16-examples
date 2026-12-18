import Quartic77.Upper.Exterior.MinorBound

/-!
# A first order inequality for the small lower cap

The derivative of the added term is divisible by the gap. The
remaining coefficients only involve the wall coordinate, because the
reciprocal root sum has a supporting affine function of the squared root.
-/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open Low77.Fractions (sl)
open ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F s x y : ℝ}

def C (s : ℝ) := 6775689/10^7+11/10*s
def liftCap (F s : ℝ) := value false sl F s+C s*gap F s^2/(2*k F s)
def lifted (F s : ℝ) := signal false sl F s - C s*drift s + gap F s/2*(C s*rate s-11/10)

def first (s : ℝ) := tame sl s+Q' s/(2*delta*Q s^2)*
  (H₂ (Q s)/U false s+H₁ (Q s)/W false s)-C s*drift s
def second (s : ℝ) := Q' s/(4*delta^2*Q s^2)*
  (H₂ (Q s)/U false s^3-H₁ (Q s)/W false s^3)+C s*rate s-11/10

theorem C_der (s : ℝ) : HasDerivAt C (11/10) s :=
  (hasDerivAt_const_mul (11/10:ℝ) (x:=s)).const_add _

theorem Valid.lift_der (v : Valid false F s) :
    HasDerivAt (liftCap F) ((weight F s-1)*lifted F s) s := by
  have hp : k F s ≠ 0 := (k_pos F s).ne'
  have h := ((C_der s).mul ((gap_der v.dom F).pow 2)).div
    ((k_der v.dom F).const_mul 2) (mul_ne_zero (by norm_num) hp)
  apply ((v.der sl).add h).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,lifted,gap_eq v.dom F]
  field_simp
  ring

theorem lift_eq (hs : ok s) (ht : Contact.height s=F) :
    liftCap F s = value false sl F s := by rw [liftCap,gap_zero hs ht]; simp

private theorem support (hx : 0 < x) (hy : 0 ≤ y) :
    1/(2*x)-(y^2-x^2)/(8*x^3) ≤ 1/(x+y) := by
  have hp := add_pos_of_pos_of_nonneg hx hy
  have hk := mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ 3*x+y by linarith)
  field_simp
  linarith only [hk]

theorem Valid.bound (v : Valid false F s) (hn : s ≤ 0)
    (hu : 0 ≤ H₂ (Q s)) (hw : 0 ≤ H₁ (Q s)) (hl : second s ≤ 0) :
    first s ≤ lifted F s := by
  let a := U false s
  let b := W false s
  let u := uAbs F (Q s)
  let w := wAbs F (Q s)
  let d := gap F s
  have eu : u^2-a^2= -d/delta := (eq_div_iff delta_pos.ne').mpr (by rw [mul_comm];exact v.du)
  have ew : w^2-b^2=d/delta := (eq_div_iff delta_pos.ne').mpr (by rw [mul_comm];exact v.dw)
  have h₁ := support (x:=a) (y:=u) v.u (Real.sqrt_nonneg _)
  have h₂ := support (x:=b) (y:=w) v.w (Real.sqrt_nonneg _)
  rw [eu] at h₁
  rw [ew] at h₂
  let e := Q' s/(delta*Q s^2)
  have hp : 0 ≤ e := div_nonneg (show 0 ≤ -2*s by linarith only [hn])
    (mul_nonneg delta_pos.le (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hw)) hp
  have hg : 0 ≤ d/2*second s := mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg v.depth (by norm_num)) hl
  refine (le_add_of_nonneg_right hg).trans ?_
  have he : first s+d/2*second s = tame sl s-C s*drift s + d/2*(C s*rate s-11/10) +
    e*(H₂ (Q s)*(1/(2*a)-(-d/delta)/(8*a^3))+H₁ (Q s)*(1/(2*b)-(d/delta)/(8*b^3))) := by
    unfold first second e a b
    field_simp [delta_pos.ne',v.dom.1.ne',v.u.ne',v.w.ne']
    ring
  rw [he]
  unfold lifted signal
  simp only [sign,Bool.false_eq_true,if_false,one_mul]
  change _ ≤ tame sl s+e*(H₂ (Q s)/(a+u)+H₁ (Q s)/(b+w))-C s*drift s+d/2*(C s*rate s-11/10)
  simp only [mul_one_div] at hh
  linarith only [hh]

end
end Lower77.Wall
