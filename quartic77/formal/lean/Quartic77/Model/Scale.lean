import Quartic77.Model.Curvature
import Quartic77.Model.Squeeze
import Quartic77.Model.Checks

/-! # The two normalizations of the clipped period -/
namespace Quartic77.Chord
open Tangency Tangency.IntPoly
set_option exponentiation.threshold 512

def dn : ℤ := 3067635027068983174625440
def cn : ℤ := 7226951647476397106540000
noncomputable def dm : ℝ := (dn:ℝ)/10^18
noncomputable def cm : ℝ := (cn:ℝ)/10^18

theorem range_dm : Range dm cm := by
  constructor <;> norm_num [dm,cm,dn,cn]

noncomputable def shape (i : Bool) := if i then inner dm else outer dm cm
noncomputable def speed (i : Bool) : ℝ := if i then 1/10^16 else 1/10^8
noncomputable def factor (i : Bool) : ℝ := if i then 10^352 else 10^184
noncomputable def gain (i : Bool) := factor i*(speed i)^2
noncomputable def energy (i : Bool) (z : ℝ) := (speed i*z)^2

def tangentRow (i : Bool) : Table :=
  if i then
    Table.zoom ⟨Row.scale (21*dn) (Row.diff hNum),10^18*hDen⟩ 21 1
  else
    ⟨List.replicate 20 0 ++ [-40*dn,0,23*cn],10^18⟩

def wallRow (i : Bool) : Table := ⟨Proposal.row0, if i then 10^60 else 10^212⟩
def zoomDen (i : Bool) : ℤ := if i then 10^28 else 10^20

variable (i : Bool)

theorem speed_pos : 0 < speed i := by cases i <;> norm_num [speed]
theorem factor_pos : 0 < factor i := by cases i <;> norm_num [factor]
theorem gain_pos : 0 < gain i := mul_pos (factor_pos i) (sq_pos_of_pos (speed_pos i))
theorem tangentRow_pos : 0 < (tangentRow i).den := by cases i <;> decide +kernel
theorem wallRow_pos : 0 < (wallRow i).den := by cases i <;> decide +kernel
theorem zoomDen_pos : 0 < zoomDen i := by cases i <;> decide +kernel

theorem energy_deriv (z : ℝ) : HasDerivAt (energy i) (2*speed i^2*z) z := by
  apply (((hasDerivAt_id' z).const_mul (speed i)).pow 2).congr_deriv
  ring

theorem shape_zero : shape i 0 = 0 := by
  cases i
  · simp [shape,outer]
  · simp [shape,Tangency.inner,period,hNum,eval]

theorem shape_deriv (z : ℝ) : HasDerivAt (shape i) ((tangentRow i).val z) z := by
  cases i
  · apply (outer_deriv dm cm z).congr_deriv
    change _ = eval (List.replicate 20 0 ++ [-40*dn,0,23*cn]) z / (↑(10^18:ℤ):ℝ)
    rw [Row.shift]
    unfold dm cm
    simp only [eval];push_cast;ring
  · have hd := ((((derivative hNum (21*z)).comp z ((hasDerivAt_id' z).const_mul 21)).const_mul dm).div_const (hDen:ℝ))
    apply hd.congr_deriv
    rw [tangentRow,if_pos rfl,Table.zoom_val _ _ _ _ (by norm_num)]
    simp only [Table.val,Int.cast_one,Int.cast_ofNat,div_one,Row.scale_eval,Row.diff_eval,Int.cast_mul,Int.cast_pow]
    unfold dm
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem wallRow_val (x : ℝ) : (wallRow i).val (u x) = gain i * P x wall := by
  rw [P,v_wall,on_wall,Mval,show first Proposal.primitive = Proposal.row0 from rfl]
  cases i <;> simp only [wallRow,Table.val,gain,speed,factor,Bool.false_eq_true,↓reduceIte,
    Int.cast_pow,Int.cast_ofNat] <;> ring

theorem wallRow_odd (x : ℝ) : (wallRow i).val (-x) = -(wallRow i).val x := by
  have he : Row.squeeze (-1) 1 1 Proposal.row0 = Row.scale (-1) Proposal.row0 := by decide +kernel
  have he' := congrArg (fun p => eval p x) he
  dsimp only at he'
  rw [Row.eval_squeeze _ _ _ _ _ (by norm_num),Row.scale_eval] at he'
  simp only [Int.cast_one,Int.cast_neg,one_pow,one_mul,div_one,neg_one_mul] at he'
  unfold Table.val wallRow
  rw [he',neg_div]

theorem zoom_scale (n : ℤ) :
    (↑(kn*n):ℝ)/zoomDen i = 10^8*κ*speed i*((n:ℝ)/100) := by
  cases i <;> simp only [zoomDen,κ,speed,Bool.false_eq_true,↓reduceIte,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] <;> ring

end Quartic77.Chord
