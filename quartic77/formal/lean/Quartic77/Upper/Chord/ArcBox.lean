import Quartic77.Upper.Chord.ArcWall
import Quartic77.Upper.Chord.ArcKnot

/-! # Dyadic arithmetic on the wall curve -/
namespace Low77.Arc
open Quartic77.Packed Fine Fractions Fractions.High
open _root_.Dyadic (Box)
local notation "D" => _root_.Dyadic.S
variable {g : Grid} {n : ℕ} {x u : ℝ} {a : Box} {q : Code g}

def dyad (g : Grid) (n : ℕ) (b : Box) :=
  let l := 2^n*b.lo/D
  constant g n l (2^n*b.hi/D+1-l)

theorem dyad_fit (g : Grid) (n : ℕ) (u : ℝ) (h : Fit a x) : Fits 0 u (dyad g n a) x := by
  apply Fits.constant
  have hl := (Quartic77.Chord.Row.ediv_bounds (2^n*a.lo) D _root_.Dyadic.Si_pos).1
  have hu := (Quartic77.Chord.Row.ediv_bounds (2^n*a.hi) D _root_.Dyadic.Si_pos).2
  have hd := _root_.Dyadic.S_pos
  rw [le_div_iff₀ hd] at hl
  rw [div_le_iff₀ hd] at hu
  push_cast at hu hl ⊢
  have h₁ := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ (2:ℝ)^n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (2:ℝ)^n by positivity)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd <;>linarith only [hu,hl,h₁,h₂]

def linear (g : Grid) (n : ℕ) (p : Line) := exactP g n [p]

theorem linear_fit (g : Grid) (n : ℕ) (p : Line) (u : ℝ) :
    Fits 0 u (linear g n p) (lin n p u) := by
  rw [←line_pack]
  exact Fits.exactP _ _ _ _ _

def calcQ (n : ℕ) (q : Code g) := dyad g n Z0I - q*q
def calcK (n : ℕ) (q : Code g) := dyad g n k0I + (dyad g n bI).factor 2*q-dyad g n aI*(q*q)
def calcX (n : ℕ) (q : Code g) (i : Bool) :=
  let a := if i then cI else eI
  dyad g n a*q + dyad g n (XI i (numI 0))

theorem calcQ_fit (n : ℕ) (h : Fits 0 u q x) (hu : |u| ≤ 1) : Fits 0 u (calcQ n q) (Q x) := by
  rw [Qpoly,pow_two]
  exact (dyad_fit g n u Z0F).sub (h.mul h (by norm_num) hu)

theorem calcK_fit (n : ℕ) (h : Fits 0 u q x) (hu : |u| ≤ 1) : Fits 0 u (calcK n q) (K x) := by
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  have hb := (dyad_fit g n u bF).factor 2
  rw [Int.cast_ofNat] at hb
  rw [K_eq,pow_two]
  exact ((dyad_fit g n u k0F).add (hb.mul h hv hu)).sub ((dyad_fit g n u aF).mul (h.mul h hv hu) hv hu)

theorem calcX_fit (n : ℕ) (h : Fits 0 u q x) (hu : |u| ≤ 1) (i : Bool) :
    Fits 0 u (calcX n q i) (X i x) := by
  have hz := dyad_fit g n u (XF i (show Fit (numI 0) 0 by simpa using numF 0))
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  cases i
  · rw [show X false x = (Quartic77.Fixed.Data.e:ℝ)*x+X false 0 by
      unfold X Quartic77.Fixed.Dyadic.ChordForm.wallW Quartic77.Fixed.Aux.W;simp]
    exact ((dyad_fit g n u eF).mul h hv hu).add hz
  · rw [show X true x = (Quartic77.Fixed.Data.c:ℝ)*x+X true 0 by
      unfold X Quartic77.Fixed.Dyadic.ChordForm.wallU Quartic77.Fixed.Aux.U;simp [sub_eq_add_neg]]
    exact ((dyad_fit g n u cF).mul h hv hu).add hz

end Low77.Arc
