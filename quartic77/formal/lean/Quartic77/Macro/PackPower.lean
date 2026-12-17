import Quartic77.Macro.PackExact
import Quartic77.Macro.TurnBase

/-! # Simultaneous fast powers and divided differences -/
namespace Low77.Packed
open Turn
set_option autoImplicit false

def expNum : List Bool → ℕ
  | [] => 1
  | i::ns => let k := expNum ns; if i then (k+k)+1 else k+k

def n2787 : List Bool := [true,true,false,false,false,true,true,true,false,true,false]
def n2788 : List Bool := [false,false,true,false,false,true,true,true,false,true,false]
def n2789 : List Bool := [true,false,true,false,false,true,true,true,false,true,false]
theorem e2787 : expNum n2787 = 2787 := by decide
theorem e2788 : expNum n2788 = 2788 := by decide
theorem e2789 : expNum n2789 = 2789 := by decide

def power (w : Model) : List Bool → Model
  | [] => w
  | i::ns =>
    let p := power w ns
    if i then p*p*w else p*p

def series (w : Model) : List Bool → Model × Model
  | [] => (w,1)
  | i::ns =>
    let (p,g) := series w ns
    if i then (p*p*w,g+p*g+p*p) else (p*p,g+p*g)

def sum (v : Model) (ns : List Bool) := (series v ns).2

noncomputable section

theorem doubleGeo (k : ℕ) (v : ℝ) : geo (k+k) v = geo k v + v^k*geo k v := by
  by_cases hv : v = 1
  · rw [hv,geo_one,geo_one,one_pow,one_mul,Nat.cast_add]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hv))
    rw [geo_id,add_mul,mul_assoc,geo_id,pow_add]
    ring

variable {t x : ℝ} {a : Model}

namespace Model.Fits

theorem power (h : Fits t a x) (ht : |t| ≤ 1) (ns : List Bool) :
    Fits t (Packed.power a ns) (x^expNum ns) := by
  induction ns with
  | nil => simpa only [Packed.power,expNum,pow_one] using h
  | cons i ns ih =>
    cases i
    · simpa only [expNum,Packed.power,Bool.false_eq_true,if_false,pow_add] using ih.mul ih ht
    · simpa only [expNum,Packed.power,if_true,pow_add,pow_one] using (ih.mul ih ht).mul h ht

theorem series (h : Fits t a x) (ht : |t| ≤ 1) (ns : List Bool) :
    Fits t (Packed.series a ns).1 (x^expNum ns) ∧
    Fits t (Packed.series a ns).2 (geo (expNum ns) x) := by
  induction ns with
  | nil =>
    constructor
    · simpa only [Packed.series,expNum,pow_one] using h
    · simp only [Packed.series,expNum,geo,Finset.sum_range_one,pow_zero]
      simpa only [Nat.cast_one] using Fits.num (t:=t) 1
  | cons i ns ih =>
    obtain ⟨hp,hg⟩ := ih
    have hd := hp.mul hp ht
    have he := hg.add (hp.mul hg ht)
    have hf (n : ℕ) : geo (n+1) x = geo n x + x^n := Finset.sum_range_succ _ _
    cases i
    · simp only [expNum,Packed.series,Bool.false_eq_true,if_false,pow_add,doubleGeo]
      exact ⟨hd,he⟩
    · simp only [expNum,Packed.series,if_true,hf,pow_add,pow_one,doubleGeo]
      exact ⟨hd.mul h ht,he.add hd⟩

theorem sum (h : Fits t a x) (ht : |t| ≤ 1) (ns : List Bool) :
    Fits t (Packed.sum a ns) (geo (expNum ns) x) :=
  (h.series ht ns).2

end Model.Fits
end
end Low77.Packed
