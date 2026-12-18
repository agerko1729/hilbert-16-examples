import Quartic77.Upper.Exterior.Packed
import Quartic77.Model.Data
import Quartic77.Upper.Chord.ArcPoint

/-! # Binary enclosures of the fixed conic and numerator coefficients -/
namespace Low77.Arc
open Quartic77.Fixed Quartic77.Packed
open Quartic77.Chord (M center digits Slot)
variable {g : Grid} {n : ℕ} {u v z : ℝ}

def param (g : Grid) (n : ℕ) (i : Slot) :=
  constant g n (2^n*digits i/M) 3

theorem param_fit (h : (2:ℤ)^n ≤ M) (i : Slot) :
    Fits u v (param g n i) (center i:ℝ) := by
  have hh : (2:ℝ)^n ≤ M := by exact_mod_cast h
  have ht := abs_le.mp (Quartic77.Chord.enclosed i)
  have ho : 0 ≤ (2:ℝ)^n := by positivity
  have hm := Quartic77.Chord.Mreal
  obtain ⟨hl,hr⟩ := Quartic77.Chord.Row.ediv_bounds (2^n*digits i) M Quartic77.Chord.Mpos
  rw [le_div_iff₀ hm] at hl
  rw [div_le_iff₀ hm] at hr
  push_cast at hl hr
  have h₁ := mul_le_mul_of_nonneg_left ht.1 ho
  have h₂ := mul_le_mul_of_nonneg_left ht.2 ho
  apply Fits.constant
  rw [abs_le,Int.cast_ofNat]
  constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith only [h₁,h₂,hl,hr,hh,hm]

def codeC (g : Grid) (n : ℕ) (i : Bool) := param g n (if i then .q else .p)
def coded (g : Grid) (n : ℕ) (i : Bool) := codeC g n (!i) - codeC g n i
def codea (g : Grid) (n : ℕ) (i : Bool) := param g n (if i then .a3 else .a0)
def codeb (g : Grid) (n : ℕ) (i : Bool) := param g n (if i then .a4 else .a1)
def codec (g : Grid) (n : ℕ) (i : Bool) := if i then param g n .a5 else Quartic77.Packed.unit g 1

theorem codeC_fit (h : (2:ℤ)^n ≤ M) (i : Bool) : Fits u v (codeC g n i) (C i) := by
  cases i
  · exact param_fit h .p
  · exact param_fit h .q

theorem coded_fit (h : (2:ℤ)^n ≤ M) (i : Bool) : Fits u v (coded g n i) (d i) := by
  have he : d i = C (!i)-C i := by
    cases i <;> simp [d,C,Quartic77.Fixed.Dyadic.ChordForm.delta]
  rw [he]
  exact (codeC_fit h _).sub (codeC_fit h _)

theorem codea_fit (h : (2:ℤ)^n ≤ M) (i : Bool) : Fits u v (codea g n i) (a i) := by
  cases i
  · exact param_fit h .a0
  · exact param_fit h .a3

theorem codeb_fit (h : (2:ℤ)^n ≤ M) (i : Bool) : Fits u v (codeb g n i) (b i) := by
  cases i
  · exact param_fit h .a1
  · exact param_fit h .a4

theorem codec_fit (h : (2:ℤ)^n ≤ M) (i : Bool) : Fits u v (codec g n i) (c i) := by
  cases i
  · have ht : c false = (1:ℤ) := by change (↑(1:ℚ):ℝ) = _;norm_num
    rw [ht]
    exact Fits.unit _ _ _ _
  · exact param_fit h .a5

def codeH (n : ℕ) (i : Bool) (x : Code g) :=
  (codea g n i).factor 5576 + x*((codeb g n i).factor 5578 + x*(codec g n i).factor 5581)

theorem codeH_fit (h : (2:ℤ)^n ≤ M) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (i : Bool)
    {x : Code g} (hz : Fits u v x z) : Fits u v (codeH n i x) (2*H i z) := by
  rw [show 2*H i z = (5576:ℤ)*a i+z*((5578:ℤ)*b i+z*((5581:ℤ)*c i)) by
    rw [H_eq,Chart.m_eq];push_cast;ring]
  exact ((codea_fit h i).factor _).add (hz.mul (((codeb_fit h i).factor _).add
    (hz.mul ((codec_fit h i).factor _) hu hv)) hu hv)

end Low77.Arc
