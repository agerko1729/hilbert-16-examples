import Quartic77.Upper.TauForm

/-! Exact intervals for six small rectangles in the region between the conics. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Chord (Box M)
set_option exponentiation.threshold 512
open Tau (Term)
inductive Place where
  | wall (j : Bool)
  | peak (j : Bool)
  | saddle (j : Bool)
namespace Place
def signed (j : Bool) (v : ℤ) := if j then v else -v
def xi : Place → ℤ
  | .wall true => 9329502124173133144740
  | .wall false => -1246888548899855047006
  | .peak j => signed j 1085999356480148009563
  | .saddle j => signed j 9301888404313964373082
def yi : Place → ℤ
  | .wall _ => -2834113147416682578660
  | .peak j => signed j 2895605184114665230374
  | .saddle j => signed j (-3488681701688473576950)
def point (n : ℤ) := (n:ℝ)/10^22
def x (t : Place) := point t.xi
def y (t : Place) := point t.yi
def radius := Clear.dec 21
def Near (t : Place) (a b : ℝ) := |a-t.x| ≤ radius ∧ |b-t.y| ≤ radius
def raw (n : ℤ) : Box := ⟨[[n*10^358]],10^359⟩
theorem bare {n : ℤ} {a : ℝ} (h : |a-point n| ≤ radius) : (raw n).Within 0 0 a := by
  apply Tau.singleton
  have he : ((n*10^358:ℤ):ℝ) = M*point n := by
    rw [Chord.Mval,point,show (10:ℝ)^380 = 10^358*10^22 from pow_add _ 358 22]
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    field_simp
  have hv : (M:ℝ)*radius=(10:ℝ)^359 := by
    rw [Chord.Mval,radius,Clear.dec,one_div_pow,mul_one_div,
      show (10:ℝ)^380=10^359*10^21 from pow_add _ 359 21,mul_div_cancel_right₀ _ (by positivity)]
  rw [he,←mul_sub,abs_mul,abs_of_pos Chord.Mreal,abs_sub_comm,Int.cast_pow,Int.cast_ofNat,←hv]
  exact mul_le_mul_of_nonneg_left h Chord.Mreal.le

def bd (t : Place) : Term → Box
  | .extra i => Tau.enc i
  | .x => raw t.xi
  | .y => raw t.yi
  | .int n => Box.int n
  | .add u v => (t.bd u).plus (t.bd v)
  | .sub u v => (t.bd u).minus (t.bd v)
  | .mul u v => Term.times (t.bd u) (t.bd v)
variable (t : Place) {a b : ℝ}
theorem sound (e : Term) (h : t.Near a b) : (t.bd e).Within 0 0 (e.val true a b) := by
  induction e with
  | extra j => exact Tau.numbers j true
  | x => exact bare h.1
  | y => exact bare h.2
  | int n => exact Box.int_ok _ _ _
  | add _ _ u v => exact u.plus v
  | sub _ _ u v => exact u.minus v
  | mul _ _ u v => exact Term.times_ok u v
def lo (e : Term) := Term.read (t.bd e) - (t.bd e).err
def hi (e : Term) := Term.read (t.bd e) + (t.bd e).err
theorem bounds (e : Term) (h : t.Near a b) :
    (t.lo e:ℝ) ≤ (M:ℝ)*e.val true a b ∧ (M:ℝ)*e.val true a b ≤ t.hi e := by
  have he := t.sound e h
  rw [Box.Within,Term.read_eq,abs_le] at he
  unfold lo hi
  push_cast
  constructor <;> linarith only [he.1,he.2]
def works := 0 < t.lo Tau.den ∧ 0 < t.lo (Tau.first.part true) ∧
  (0 < t.lo Tau.curl ∨ t.hi Tau.curl < 0)
  deriving Decidable
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem valid : t.works := by
  cases t with
  | wall j => cases j <;> decide +kernel
  | peak j => cases j <;> decide +kernel
  | saddle j => cases j <;> decide +kernel
end Place
end Detect

end
end Quartic77.Upper
