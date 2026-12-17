import Quartic77.Macro.PackExact

/-!
# Rational operations on a short interval

The Newton iterates only propose coefficients. Their correctness is
tested by residuals over the entire interval.
-/
namespace Low77.Packed
open MidChord.Poly hiding S
open Full77
set_option autoImplicit false

namespace Newton
def crop (z : ℤ) := z - Pack.unit (slots*cap)*Pack.digit (slots*cap) z
def mul (z w : ℤ) := crop (Pack.round slots bits (2*cap) (z*w))
def iter (f : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, z => z
  | n+1, z => iter f n (f z)
def sqrtSeed (x : ℤ) := iter (fun y => (y + S*S*S/(x*y))/2) 18 S
def inv (a : Model) :=
  let x := crop a.code
  let y := iter (fun y => mul y (2*S - mul x y)) 6 (S*S/head x)
  unpack cap y
def root (a : Model) :=
  let x := crop a.code
  let y := iter (fun y => mul y (mul (S/2) (3*S - mul x (mul y y)))) 6 (sqrtSeed (head x))
  unpack cap y
end Newton

namespace Model

def recipWith (a : Model) (p : P) :=
  let y := poly p 0
  poly p (100*(a*y-1).sharp)
def rootWith (a : Model) (p : P) :=
  let y := poly p 0
  if wt p.tail ≤ p.headD 0 then poly p (100*(a*y*y-1).sharp) else literal 0 (100*S)

def recip (a : Model) := a.recipWith (Newton.inv a)
def root (a : Model) := a.rootWith (Newton.root a)

noncomputable section
variable {t x : ℝ} {a : Model}

theorem Fits.one : Fits t 1 1 := by
  simpa only [Nat.cast_one] using Fits.num (t:=t) 1

private theorem residual {e x z : ℝ} (h : 1/100 ≤ x) (hw : |z*x| ≤ e) : |z| ≤ 100*e := by
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) h)] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left h (abs_nonneg z)]

theorem Fits.recipWith (h : Fits t a x) (ht : |t| ≤ 1) (hx : 1/100 ≤ x) (p : P) :
    Fits t (recipWith a p) (1/x) := by
  let y := Model.approx p t
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hh := ((h.mul (Fits.approx p) ht).sub Fits.one).sharp ht
  have he : |(S:ℝ)*(1/x-y)*x| = |(S:ℝ)*(x*y-1)| := by
    rw [←abs_neg]; congr 1; field_simp; ring
  apply Fits.loose
  rw [Int.cast_mul,Int.cast_ofNat]
  exact residual hx (he.le.trans hh)

theorem Fits.rootWith (h : Fits t a x) (ht : |t| ≤ 1) (hx : 1/100 ≤ Real.sqrt x) (p : P) :
    Fits t (rootWith a p) (1/Real.sqrt x) := by
  let r := Real.sqrt x
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hx
  have he : r^2 = x := Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  unfold Model.rootWith
  split_ifs with hp
  · let y := Model.approx p t
    have hy : 0 ≤ y := div_nonneg (ev_pos _ hp ht) Sr.le
    have h₁ := (((h.mul (Fits.approx p) ht).mul (Fits.approx p) ht).sub Fits.one).sharp ht
    have h₂ : 1/100 ≤ r*(1+y*r) :=
      hx.trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (mul_nonneg hy hr.le)))
    have h₃ : |(S:ℝ)*(1/r-y)*(r*(1+y*r))| = |(S:ℝ)*(x*y*y-1)| := by
      rw [←abs_neg,←he]
      congr 1
      field_simp
      ring
    apply Fits.loose
    rw [Int.cast_mul,Int.cast_ofNat]
    exact residual h₂ (h₃.le.trans h₁)
  · apply Fits.literal
    rw [Int.cast_zero,sub_zero,Int.cast_mul,Int.cast_ofNat,abs_of_pos (mul_pos Sr (one_div_pos.mpr hr)),
      mul_comm 100]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr (by linarith only [hx])) Sr.le

theorem Fits.recip (h : Fits t a x) (ht : |t| ≤ 1) (hx : 1/100 ≤ x) : Fits t a.recip (1/x) :=
  h.recipWith ht hx _

theorem Fits.root (h : Fits t a x) (ht : |t| ≤ 1) (hx : 1/100 ≤ Real.sqrt x) :
    Fits t a.root (1/Real.sqrt x) :=
  h.rootWith ht hx _

end
end Model
end Low77.Packed
