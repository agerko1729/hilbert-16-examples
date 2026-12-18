import Quartic77.Full.FOPackTrim
import Mathlib.Analysis.Complex.AbsMax

/-! Two variables in a single Kronecker encoding. The first exponent
wraps at the stride, with a controlled cost at every multiplication. -/
namespace Whole77.Bivariate
open MidChord.Poly
set_option autoImplicit false

structure Layout where
  degree : ℕ
  weight : ℕ
  bits : ℕ
  room : ℕ
  cap : ℕ

namespace Layout
variable (l : Layout)
def stride := l.degree+1
def block := l.bits+l.room+2
def S := Full77.Pack.unit l.bits
def B := Full77.Pack.unit l.block
def cost (i : ℕ) := Full77.Pack.unit (l.weight*(i%l.stride))
def high := Full77.Pack.unit (l.weight*l.stride)

theorem pos : 0 < l.stride := Nat.succ_pos _
theorem sp : 0 < l.S := Full77.Pack.unit_pos _
theorem sr : (0:ℝ) < l.S := Int.cast_pos.mpr l.sp
theorem hp : 0 < l.high := Full77.Pack.unit_pos _
theorem hr : (0:ℝ) < l.high := Int.cast_pos.mpr l.hp
theorem cp (i : ℕ) : 0 < l.cost i := Full77.Pack.unit_pos _
theorem cr (i : ℕ) : (0:ℝ) < l.cost i := Int.cast_pos.mpr (l.cp _)
theorem c0 : l.cost 0=1 := by simp [cost,Full77.Pack.unit]
theorem cmax (i : ℕ) : l.cost i ≤ l.high := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.mod_lt _ l.pos).le)
theorem cmul (i j : ℕ) : l.cost (i+j) ≤ l.cost i*l.cost j := by
  rw [cost,cost,cost,←Full77.Pack.unit_add,←Nat.mul_add,Nat.add_mod]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
theorem carry (i j : ℕ) (hj : l.stride ≤ i%l.stride+j%l.stride) : l.high ≤ l.cost i*l.cost j := by
  rw [cost,cost,←Full77.Pack.unit_add,←Nat.mul_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj)

def mass : P → ℕ → ℤ
  | [],_ => 0
  | c::p,i => |c| * l.cost i + mass p (i+1)

theorem mw (p : P) (i : ℕ) : wt p ≤ l.mass p i := by
  induction p generalizing i with
  | nil => exact le_rfl
  | cons c p ih =>
    rw [wt_cons,mass]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (by have := l.cp i;omega)) (ih _)
theorem mp (p : P) (i : ℕ) : 0 ≤ l.mass p i := (wt_nn _).trans (l.mw _ _)
theorem mr (p : P) (i : ℕ) : (0:ℝ) ≤ l.mass p i := Int.cast_nonneg (l.mp _ _)
theorem madd (p q : P) (i : ℕ) : l.mass (plus p q) i ≤ l.mass p i+l.mass q i := by
  induction p generalizing q i with
  | nil => simp [plus,mass]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,mass]
    | cons d q =>
      rw [plus,mass,mass,mass]
      linarith only [mul_le_mul_of_nonneg_right (abs_add_le c d) (l.cp i).le,ih q (i+1)]

theorem mscale (c : ℤ) (p : P) (i : ℕ) : l.mass (scale c p) i=|c| *l.mass p i := by
  induction p generalizing i with
  | nil => simp [scale,mass]
  | cons d p ih => rw [scale,mass,abs_mul,mass,ih];ring

theorem mshift (p : P) (i j : ℕ) : l.mass p (i+j) ≤ l.cost i*l.mass p j := by
  induction p generalizing j with
  | nil => simp [mass]
  | cons d p ih =>
    rw [mass,mass,Nat.add_assoc]
    linarith only [ih (j+1),mul_le_mul_of_nonneg_left (l.cmul i j) (abs_nonneg d)]

theorem mtimes (p q : P) (i j : ℕ) : l.mass (times p q) (i+j) ≤ l.mass p i*l.mass q j := by
  induction p generalizing i with
  | nil => simp [times,mass]
  | cons d p ih =>
    rw [times,mass]
    refine (l.madd _ _ _).trans ?_
    rw [mscale,mass,abs_zero,zero_mul,zero_add,show i+j+1=i+1+j by omega]
    linarith only [ih (i+1),mul_le_mul_of_nonneg_left (l.mshift q i j) (abs_nonneg d)]
end Layout

structure At (l : Layout) where
  u : ℂ
  v : ℂ
  us : ‖u‖ ≤ 1
  vs : ‖v‖ ≤ 1

namespace At
noncomputable section
variable {l : Layout} (a : At l)

def mono (i : ℕ) := a.u^(i%l.stride)*a.v^(i/l.stride)
theorem one : a.mono 0=1 := by simp [mono]
theorem bound (i : ℕ) : ‖a.mono i‖ ≤ 1 := by
  rw [mono,norm_mul,norm_pow,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) a.us) (by positivity) (pow_le_one₀ (norm_nonneg _) a.vs)
theorem product (i j : ℕ) :
    ‖a.mono (i+j)-a.mono i*a.mono j‖*(l.high:ℝ) ≤ 2*(l.cost i:ℝ)*(l.cost j:ℝ) := by
  by_cases h : l.stride ≤ i%l.stride+j%l.stride
  · have hm : ‖a.mono i*a.mono j‖ ≤ 1 := by
      rw [norm_mul];exact mul_le_one₀ (a.bound i) (norm_nonneg _) (a.bound j)
    have hh : ‖a.mono (i+j)-a.mono i*a.mono j‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith only [a.bound (i+j),hm])
    have hn : (l.high:ℝ) ≤ (l.cost i:ℝ)*l.cost j := by exact_mod_cast l.carry i j h
    linarith only [mul_le_mul_of_nonneg_right hh l.hr.le,hn]
  · have he : a.mono (i+j)=a.mono i*a.mono j := by
      unfold mono
      rw [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_not_ge h),Nat.add_div l.pos,if_neg h,Nat.add_zero,pow_add,pow_add]
      ring
    rw [he,sub_self,norm_zero,zero_mul]
    exact (mul_pos (mul_pos (by norm_num) (l.cr _)) (l.cr _)).le

def value : P → ℕ → ℂ
  | [],_ => 0
  | c::p,i => (c:ℂ)*a.mono i+value p (i+1)
theorem norm_int (c : ℤ) : ‖(c:ℂ)‖ = (|c|:ℤ) := by
  rw [Int.cast_abs,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
theorem small (p : P) (i : ℕ) : ‖a.value p i‖ ≤ wt p := by
  induction p generalizing i with
  | nil => simp [value,wt]
  | cons c p ih =>
    rw [value,wt_cons,Int.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [norm_mul,←norm_int]
    exact mul_le_of_le_one_right (norm_nonneg _) (a.bound i)
theorem add (p q : P) (i : ℕ) : a.value (plus p q) i=a.value p i+a.value q i := by
  induction p generalizing q i with
  | nil => simp [plus,value]
  | cons c p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons d q => rw [plus,value,value,value,ih,Int.cast_add];ring
theorem scaled (c : ℤ) (p : P) (i : ℕ) : a.value (scale c p) i=c*a.value p i := by
  induction p generalizing i with
  | nil => simp [scale,value]
  | cons d p ih => rw [scale,value,value,ih,Int.cast_mul];ring

end
end At
end Whole77.Bivariate
