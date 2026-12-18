import Quartic77.Model.Transport
import Quartic77.Flow.CCNominalContacts

/-! # The height function on the two small chord rectangles -/

namespace Quartic77.Chord
open Fixed Fixed.Dyadic
open Set
noncomputable section
set_option exponentiation.threshold 512

abbrev ξ : ℝ := Contact.xi
abbrev wall : ℝ := -(Data.d:ℝ)
abbrev Q := Chart.Q
abbrev K := Chart.K

def F (x y : ℝ) := ChordForm.height (Fixed.Aux.U x y) (Fixed.Aux.W x y)
def D (x y : ℝ) := Q x y * K x y
def Rx := real Word.Rx
def Ry := real Word.Ry
def Fx (x y : ℝ) := Rx x y / (2789*D x y)
def Fy (x y : ℝ) := Ry x y / (2789*D x y)

local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)

theorem wordQ (x y : ℝ) : real Word.Q x y = Q x y := by
  change (↑(1:ℤ):ℝ)-Fixed.Aux.U x y*Fixed.Aux.U x y-Fixed.Aux.W x y*Fixed.Aux.W x y = _
  rw [Int.cast_one]; unfold Q Chart.Q Fixed.Aux.Q; ring

theorem wordK (x y : ℝ) : real Word.K x y = K x y := by
  change (↑(1:ℤ):ℝ)-p*Fixed.Aux.U x y*Fixed.Aux.U x y-q*Fixed.Aux.W x y*Fixed.Aux.W x y = _
  rw [Int.cast_one]; unfold K Chart.K Fixed.Aux.K; ring

theorem wordD (x y : ℝ) : real Word.D x y = D x y := by
  change real Word.Q x y * real Word.K x y = _
  rw [wordQ,wordK,D]

theorem wordX (x y : ℝ) : real Word.X x y = D x y * Ry x y := by
  change real Word.D x y * Ry x y = _
  rw [wordD]

theorem wordY (x y : ℝ) : real Word.Y x y = D x y * Rx x y := by
  change real Word.D x y * Rx x y = _
  rw [wordD]

theorem rx_eq (x y : ℝ) : Rx x y =
    -2*(c*Fixed.Aux.U x y*(2789*K x y+p*Q x y) + e*Fixed.Aux.W x y*(2789*K x y+q*Q x y)) := by
  change (↑(-2:ℤ):ℝ) *
    (c*(Fixed.Aux.U x y*((↑(2789:ℤ):ℝ)*real Word.K x y + p*real Word.Q x y)) +
     e*(Fixed.Aux.W x y*((↑(2789:ℤ):ℝ)*real Word.K x y + q*real Word.Q x y))) = _
  rw [wordQ,wordK]; push_cast; ring

theorem ry_eq (x y : ℝ) : Ry x y =
    2*(e*Fixed.Aux.U x y*(2789*K x y+p*Q x y) - c*Fixed.Aux.W x y*(2789*K x y+q*Q x y)) := by
  change (↑(2:ℤ):ℝ) *
    (e*(Fixed.Aux.U x y*((↑(2789:ℤ):ℝ)*real Word.K x y + p*real Word.Q x y)) -
     c*(Fixed.Aux.W x y*((↑(2789:ℤ):ℝ)*real Word.K x y + q*real Word.Q x y))) = _
  rw [wordQ,wordK]; push_cast; ring

variable {x y : ℝ}

theorem df_eq (a b : ℝ) (hq : Q x y ≠ 0) (hk : K x y ≠ 0) :
    ChordForm.df (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b) =
      Fx x y * a + Fy x y * b := by
  rw [Fx,Fy,rx_eq,ry_eq,D,ChordForm.df,Chart.m_eq]
  change Fixed.Aux.dQ _ _ _ _ / Q x y + Fixed.Aux.dK _ _ _ _ / K x y / 2789 = _
  generalize Fixed.Aux.U x y = u,Fixed.Aux.W x y = w
  simp only [Fixed.Aux.U,Fixed.Aux.W,Fixed.Aux.dQ,Fixed.Aux.dK]
  field_simp
  ring

theorem F_deriv {X Y : ℝ → ℝ} {a b t : ℝ} (hx : HasDerivAt X a t) (hy : HasDerivAt Y b t)
    (hq : Q (X t) (Y t) ≠ 0) (hk : K (X t) (Y t) ≠ 0) :
    HasDerivAt (fun r => F (X r) (Y r)) (Fx (X t) (Y t)*a + Fy (X t) (Y t)*b) t := by
  have hu : HasDerivAt (fun r => Fixed.Aux.U (X r) (Y r)) (Fixed.Aux.U a b) t :=
    (hx.const_mul _).sub (hy.const_mul _)
  have hw : HasDerivAt (fun r => Fixed.Aux.W (X r) (Y r)) (Fixed.Aux.W a b) t :=
    (hx.const_mul _).add (hy.const_mul _)
  rw [←df_eq a b hq hk]
  exact ChordForm.height_deriv hu hw hq hk

private def dev (w : Word) (n a b : ℤ) :=
  (Box.times (2*n) (w.boxes Proposal.boxes)).minus (Box.int (a+b))

private def check (w : Word) (n a b : ℤ) : Prop :=
  Bi.weight 1 (dev w n a b).data + (dev w n a b).err < M*(b-a)

private instance (w : Word) (n a b : ℤ) : Decidable (check w n a b) := by
  unfold check
  infer_instance

private theorem range (h : Near x y) (w : Word) (n a b : ℤ)
    (hc : check w n a b) :
    (a:ℝ) < n*real w x y ∧ (n:ℝ)*real w x y < b := by
  have hs := ((Word.sound h.1 h.2 (inputs_ok x y) w).times (2*n)).minus
    (Box.int_ok (a+b) (u x) (v y))
  have hp := hs.weighted 1 (by norm_num) (by simpa using h.1) (by simpa using h.2)
  have he : (↑(Bi.weight 1 (dev w n a b).data + (dev w n a b).err):ℝ) <
      (M:ℝ) * ((b:ℝ)-a) := by exact_mod_cast hc
  have hh := abs_lt.mp (lt_of_mul_lt_mul_left (hp.trans_lt he) Mreal.le)
  push_cast at hh
  change -((b:ℝ)-a) < 2*(n:ℝ)*real w x y-((a:ℝ)+b) ∧
    2*(n:ℝ)*real w x y-((a:ℝ)+b) < b-a at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem Near.chart (h : Near x y) :
    0 < Q x y ∧ 0 < K x y ∧ 1/5 < D x y ∧ D x y < 1/4 ∧ 375 < Ry x y := by
  have a := range h .Q 1 0 1 (by decide +kernel)
  have b := range h .K 1 0 1 (by decide +kernel)
  have g := range h .D 100 20 25 (by decide +kernel)
  have t := range h .Ry 1 375 450 (by decide +kernel)
  rw [wordQ] at a; rw [wordK] at b; rw [wordD] at g
  unfold Ry
  push_cast at a b g t
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [a.1,b.1,g.1,g.2,t.1]

theorem Near.fy (h : Near x y) : 1/2 < Fy x y := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h.chart
  rw [Fy,lt_div_iff₀ (by linarith : 0 < 2789*D x y)]
  linarith

theorem Near.X (h : Near x y) : 1 < real Word.X x y := by
  rw [wordX]
  obtain ⟨_,_,h₁,_,h₂⟩ := h.chart
  nlinarith

theorem wall_eq (x : ℝ) : F x wall = Contact.height x := rfl
theorem v_wall : v wall = 0 := by
  change 10^15 * (-(Input.d:ℝ) + (Input.d:ℝ)) = 0
  ring

end
end Quartic77.Chord
