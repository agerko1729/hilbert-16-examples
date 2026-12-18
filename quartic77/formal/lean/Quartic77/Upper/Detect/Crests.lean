import Quartic77.Upper.Detect.Basics
import Quartic77.Upper.Detect.Landmarks
import Quartic77.Upper.Exterior.Maxima
import Quartic77.Upper.Exterior.WholeBase

/-! Centers of the certified rectangles and the two axis radii. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

def par (j : Bool) : ℚ := if j then Data.q else Data.p
def Z (j : Bool) : ℝ := 2789*(1-1/(par j:ℝ))/2790
def R (j : Bool) : ℝ := Real.sqrt (1-Z j)
def axis (j b : Bool) := if j then Place.peak b else Place.saddle b
def sign (b : Bool) : ℝ := if b then 1 else -1
def X₀ (j : Bool) := (if j then e else c)*R j
def Y₀ (j : Bool) := (if j then c else -e)*R j

theorem par_b (j : Bool) : 101/100 < (par j:ℝ) ∧ (par j:ℝ) < 11 := by
  cases j
  · exact ⟨Chart.p_bounds.1,Chart.p_bounds.2.trans (by norm_num)⟩
  · exact ⟨lt_trans (by norm_num) Chart.q_bounds.1,Chart.q_bounds.2.trans (by norm_num)⟩
theorem zpeak : Z true=Peak77.Whole.C := rfl
theorem zeq (j : Bool) : 2790*(par j:ℝ)*Z j = 2789*((par j:ℝ)-1) := by
  have hl := (par_b j).1
  unfold Z
  field_simp [show (par j:ℝ) ≠ 0 by linarith only [hl]]
theorem zb (j : Bool) : 1/200 ≤ Z j ∧ Z j ≤ 95/100 := by
  obtain ⟨hl,hr⟩ := par_b j
  have a : 1/11 ≤ 1/(par j:ℝ) := one_div_le_one_div_of_le (by linarith) hr.le
  have b : 1/(par j:ℝ) ≤ 1/(101/100) := one_div_le_one_div_of_le (by norm_num) hl.le
  unfold Z
  constructor <;> linarith only [a,b]
theorem r2 (j : Bool) : R j ^ 2 = 1-Z j := Real.sq_sqrt (by linarith only [(zb j).2])
theorem rb (j : Bool) : 1/5 ≤ R j ∧ R j ≤ 1 := by
  have hh : 0 ≤ R j := Real.sqrt_nonneg _
  constructor <;> nlinarith only [r2 j,(zb j).1,(zb j).2,hh]

def encl (i : ℤ) (w : ℚ) (j : Bool) : Prop :=
  let v := w^2*(1-2789*(1-1/par j)/2790)
  0 ≤ i ∧ 0 ≤ w ∧ ((i:ℚ)/10^22)^2 ≤ v ∧ v ≤ (((i:ℚ)+1)/10^22)^2
  deriving Decidable
theorem checked (j : Bool) :
    encl (axis j true).xi (if j then Data.e else Data.c) j ∧
    encl (if j then (axis j true).yi else -(axis j true).yi) (if j then Data.c else Data.e) j := by
  cases j <;> decide +kernel

theorem fill {i : ℤ} {w : ℚ} {j : Bool} (h : encl i w j) :
    |(w:ℝ)*R j - Place.point i| ≤ 1/10^22 := by
  have ha : (0:ℝ) ≤ i := by exact_mod_cast h.1
  have hb : (0:ℝ) ≤ w := by exact_mod_cast h.2.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr h.2.2.1
  have hv := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2
  push_cast at hu hv
  have he : ((w:ℝ)*R j)^2=(w:ℝ)^2*(1-2789*(1-1/(par j:ℝ))/2790) := by rw [mul_pow,r2,Z]
  rw [←he] at hu hv
  have hp := mul_nonneg hb (Real.sqrt_nonneg (1-Z j))
  change 0 ≤ (w:ℝ)*R j at hp
  have h₁ := (sq_le_sq₀ (by positivity : (0:ℝ) ≤ (i:ℝ)/10^22) hp).mp hu
  have h₂ := (sq_le_sq₀ hp (by positivity : (0:ℝ) ≤ ((i:ℝ)+1)/10^22)).mp hv
  rw [abs_le, Place.point]
  constructor <;> linarith only [h₁,h₂]

theorem locate (j b : Bool) : |sign b*X₀ j-(axis j b).x| ≤ 1/10^22 ∧
    |sign b*Y₀ j-(axis j b).y| ≤ 1/10^22 := by
  obtain ⟨ha,hb⟩ := checked j
  have hx := abs_le.mp (fill ha)
  have hy := abs_le.mp (fill hb)
  cases j <;> cases b <;>
    simp only [axis,X₀,Y₀,Place.x,Place.y,Place.xi,Place.yi,Place.point,Place.signed,sign,
      Bool.false_eq_true,if_false,if_true,Int.cast_neg,abs_le] at hx hy ⊢ <;>
    constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem wallX (j : Bool) : (Place.wall j).x=Lower77.Marks.lo j := by cases j <;> rfl
theorem wallY (j : Bool) : |-d-(Place.wall j).y| ≤ 1/10^22 := by
  have a : |-(Data.d:ℚ)-(Place.wall true).yi/10^22| ≤ 1/10^22 := by decide +kernel
  have b := (Rat.cast_le (K:=ℝ)).mpr a
  push_cast at b
  exact b
end Detect

end
end Quartic77.Upper
