import Quartic77.Upper.Full.GridEstimate
import Quartic77.Upper.Full.BroadEstimate

/-! Direct bounds on the coefficient sums and on departure from the
spherical radius. -/
namespace Whole77.Broad
open Full77.Level (Rows val dx S Sp)
open MidChord.Poly (P wt plus ev times)
set_option autoImplicit false
def mass : Rows → ℤ
  | [] => 0
  | p::ps => wt p+mass ps
def mag (p : Rows) : ℚ := mass p/(S:ℚ)
def first (n : ℤ) : Rows → Rows
  | [] => [[n]]
  | p::ps => plus [n] p::ps
def Panel.denom (P : Panel) : ℤ := P.center.den*P.scale.den
def Panel.raw (P : Panel) : MidChord.Poly.P :=
  let a := P.center.num*(P.scale.den:ℤ)
  let b := P.scale.num*(P.center.den:ℤ)
  [P.denom^2+a^2,2*a*b,b^2]
def Panel.correct (P : Panel) := first (-P.denom^2*S) (P.v.map (times P.raw))
structure Panel.Sized (P : Panel) : Prop where
  lo : -1 ≤ P.lo
  hi : P.hi ≤ 1
  valid : P.lo<P.hi
  shape : mag P.correct ≤ (P.denom:ℚ)^2/100
  vd : mag (dx P.v) ≤ 10*P.scale
  a : mag P.a ≤ 10^6
  ad : mag (dx P.a) ≤ 10^6*P.scale
  hd : mag (dx P.z) ≤ 10^6*P.scale

def Panel.good (P : Panel) : Prop :=
  -1 ≤ P.lo ∧
  P.hi ≤ 1 ∧
  P.lo<P.hi ∧
  mag P.correct ≤ (P.denom:ℚ)^2/100 ∧
  mag (dx P.v) ≤ 10*P.scale ∧
  mag P.a ≤ 10^6 ∧
  mag (dx P.a) ≤ 10^6*P.scale ∧
  mag (dx P.z) ≤ 10^6*P.scale
  deriving Decidable

theorem Panel.sized {P : Panel} (hp : P.good) : P.Sized := by
  obtain ⟨lo,hi,valid,shape,vd,a,ad,hd⟩ := hp
  exact ⟨lo,hi,valid,shape,vd,a,ad,hd⟩

noncomputable section
theorem eval_size (p : Rows) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) : |Full77.Level.eval p x y| ≤ mass p := by
  induction p with
  | nil => simp [Full77.Level.eval,mass]
  | cons c p ih =>
    rw [Full77.Level.eval,mass,Int.cast_add]
    refine (abs_add_le _ _).trans (add_le_add (MidChord.Poly.bound _ hx) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ih
theorem val_size (p : Rows) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) : |val p x y| ≤ mag p := by
  rw [mag,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,val,abs_div,abs_of_pos Sp]
  exact div_le_div_of_nonneg_right (eval_size p hx hy) Sp.le

theorem eval_first (n : ℤ) (p : Rows) (x y : ℝ) : Full77.Level.eval (first n p) x y=n+Full77.Level.eval p x y := by
  cases p with
  | nil => simp [Full77.Level.eval,first,ev]
  | cons a p => rw [first,Full77.Level.eval,Full77.Level.eval,MidChord.Poly.ev_plus,ev,ev];ring

theorem eval_mul (a : P) (p : Rows) (x y : ℝ) :
    Full77.Level.eval (p.map (times a)) x y=ev a x*Full77.Level.eval p x y := by
  induction p with
  | nil => simp [Full77.Level.eval]
  | cons c p ih => rw [List.map_cons,Full77.Level.eval,Full77.Level.eval,MidChord.Poly.ev_times,ih];ring

def Panel.t (P : Panel) (j : ℝ) := (P.center:ℝ)+(P.scale:ℝ)*j

namespace Panel
variable (P : Panel)
theorem ends : P.t (-1)=P.lo ∧ P.t 1=P.hi := by
  simp only [t,center,scale,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  constructor <;> ring
theorem denom_pos : (0:ℝ) < P.denom := by
  rw [denom,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_pos (Nat.cast_pos.mpr P.center.den_pos) (Nat.cast_pos.mpr P.scale.den_pos)
theorem raw_value (j : ℝ) : ev P.raw j=(P.denom:ℝ)^2*(1+P.t j^2) := by
  simp only [raw,ev,denom,t,mul_zero,add_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,Rat.cast_def]
  have hu : (P.center.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.center.den_pos.ne'
  have hv : (P.scale.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.scale.den_pos.ne'
  field_simp
  ring
theorem corrected (j y : ℝ) : val P.correct j y=(P.denom:ℝ)^2*((1+P.t j^2)*val P.v j y-1) := by
  rw [val,correct,eval_first,eval_mul,raw_value,Int.cast_mul,Int.cast_neg,Int.cast_pow,val]
  field_simp [Sp.ne']
  ring

variable {P} (h : P.Sized)
include h
theorem Sized.positive : (0:ℝ) < P.scale := by
  have he : 0 < P.scale := div_pos (sub_pos.mpr h.valid) (by norm_num)
  exact Rat.cast_pos.mpr he
theorem Sized.normal {j y : ℝ} (hj : |j|≤1) (hy : |y|≤1) : |(1+P.t j^2)*val P.v j y-1| ≤ 1/100 := by
  have hs := (val_size P.correct hj hy).trans (Rat.cast_le.mpr h.shape)
  rw [corrected,abs_mul,abs_of_nonneg (sq_nonneg _),Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] at hs
  apply le_of_mul_le_mul_left _ (pow_pos P.denom_pos 2)
  linarith only [hs]

theorem Sized.speed {a : Rows} {B : ℚ} (ha : mag (dx a) ≤ B*P.scale)
    {j y : ℝ} (hj : |j|≤1) (hy : |y|≤1) : |((1/P.scale:ℚ):ℝ)*val (dx a) j y| ≤ B := by
  have he := (val_size (dx a) hj hy).trans (Rat.cast_le.mpr ha)
  rw [Rat.cast_mul] at he
  rw [Rat.cast_div,Rat.cast_one,one_div_mul_eq_div,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
  exact he
end Panel

def univ (p : P) (x : ℝ) := ev p x/(S:ℝ)
theorem column_eq (p : P) (j y : ℝ) : val (column p) j y=univ p y := by
  unfold val univ
  congr 1
  induction p with
  | nil => rfl
  | cons c p ih =>
    change ev [c] j+y*Full77.Level.eval (column p) j y=_
    rw [ih,ev,ev,mul_zero,add_zero,ev]

end
end Whole77.Broad
