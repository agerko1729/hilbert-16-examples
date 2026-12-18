import Quartic77.Upper.Full.Bivariate

namespace Whole77.Bivariate
open MidChord.Poly
set_option autoImplicit false
noncomputable section

namespace At
variable {l : Layout} (a : At l)

theorem wrap (p : P) (i j : ℕ) :
    ‖a.value p (i+j)-a.mono i*a.value p j‖*(l.high:ℝ) ≤ 2*(l.cost i:ℝ)*(l.mass p j:ℝ) := by
  induction p generalizing j with
  | nil => simp [value,Layout.mass]
  | cons c p ih =>
    have he : a.value (c::p) (i+j)-a.mono i*a.value (c::p) j =
        (c:ℂ)*(a.mono (i+j)-a.mono i*a.mono j)+
        (a.value p (i+(j+1))-a.mono i*a.value p (j+1)) := by
      rw [value,value,Nat.add_assoc];ring
    rw [he,Layout.mass,Int.cast_add,Int.cast_mul,←norm_int]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) l.hr.le).trans ?_
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left (a.product i j) (norm_nonneg (c:ℂ)),ih (j+1)]

theorem mul_error (p q : P) (i j : ℕ) :
    ‖a.value (times p q) (i+j)-a.value p i*a.value q j‖*(l.high:ℝ) ≤
      2*(l.mass p i:ℝ)*(l.mass q j:ℝ) := by
  induction p generalizing i with
  | nil => simp [times,value,Layout.mass]
  | cons c p ih =>
    have he : a.value (times (c::p) q) (i+j)-a.value (c::p) i*a.value q j =
        (c:ℂ)*(a.value q (i+j)-a.mono i*a.value q j)+
        (a.value (times p q) (i+1+j)-a.value p (i+1)*a.value q j) := by
      rw [times,add,scaled,value,value,show i+j+1=i+1+j by omega,Int.cast_zero]
      ring
    rw [he,Layout.mass,Int.cast_add,Int.cast_mul,←norm_int]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) l.hr.le).trans ?_
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left (a.wrap q i j) (norm_nonneg (c:ℂ)),ih (i+1)]

theorem cut (p : P) (n i : ℕ) (he : wt (p.take n)=wt p) :
    a.value (p.take n) i=a.value p i ∧ l.mass (p.take n) i≤l.mass p i := by
  induction n generalizing p i with
  | zero =>
    have hw : wt p=0 := he.symm
    have hv := a.small p i
    rw [hw,Int.cast_zero] at hv
    exact ⟨(norm_le_zero_iff.mp hv).symm,l.mp p i⟩
  | succ n ih =>
    cases p with
    | nil => simp
    | cons c p =>
      rw [List.take_succ_cons,wt_cons,wt_cons] at he
      obtain ⟨g,h⟩ := ih p (i+1) (add_left_cancel he)
      rw [List.take_succ_cons,value,value,Layout.mass,Layout.mass,g]
      exact ⟨rfl,add_le_add_right h _⟩

theorem rounded (p : P) (i : ℕ) :
    ‖a.value p i-(l.S:ℂ)*a.value (Full77.Pack.rounded l.bits p) i‖ ≤ (p.length:ℝ)*l.S := by
  induction p generalizing i with
  | nil => simp [value,Full77.Pack.rounded]
  | cons c p ih =>
    let d := Full77.Pack.digit l.bits c
    have he : |c-d*l.S| ≤ l.S :=
      (Full77.Pack.digit_error l.bits c).trans (by have := l.sp;change l.S/2 ≤ l.S;omega)
    change ‖a.value (c::p) i-(l.S:ℂ)*a.value (d::Full77.Pack.rounded l.bits p) i‖ ≤ _
    rw [show a.value (c::p) i-(l.S:ℂ)*a.value (d::Full77.Pack.rounded l.bits p) i =
      (↑(c-d*l.S):ℂ)*a.mono i+(a.value p (i+1)-(l.S:ℂ)*a.value (Full77.Pack.rounded l.bits p) (i+1)) by
      rw [value,value,Int.cast_sub,Int.cast_mul];ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_int,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hw : ((|c-d*l.S|:ℤ):ℝ) ≤ l.S := Int.cast_le.mpr he
    linarith only [mul_le_mul hw (a.bound i) (norm_nonneg _) l.sr.le,ih (i+1)]

end At

namespace Layout
variable (l : Layout)
theorem mround (p : P) (i : ℕ) :
    l.mass (Full77.Pack.rounded l.bits p) i*l.S ≤ l.mass p i+(p.length:ℤ)*l.high*l.S := by
  induction p generalizing i with
  | nil => simp [mass,Full77.Pack.rounded]
  | cons c p ih =>
    let d := Full77.Pack.digit l.bits c
    have he : |c-d*l.S| ≤ l.S :=
      (Full77.Pack.digit_error l.bits c).trans (by have := l.sp;change l.S/2 ≤ l.S;omega)
    have hd : |d| *l.S ≤ |c|+l.S := by
      have hh := abs_sub_abs_le_abs_sub (d*l.S) c
      rw [abs_sub_comm,abs_mul,abs_of_pos l.sp] at hh
      linarith only [he,hh]
    change l.mass (d::Full77.Pack.rounded l.bits p) i*l.S ≤ _
    rw [mass,mass,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih (i+1),mul_le_mul_of_nonneg_right hd (l.cp i).le,
      mul_le_mul_of_nonneg_right (l.cmax i) l.sp.le]
end Layout
end
end Whole77.Bivariate
