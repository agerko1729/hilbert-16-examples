import Quartic77.Upper.NullRule
import Quartic77.Model.Data

/-! Input enclosures valid on both sides of tangency. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

open Chord
def wide : Box := ⟨[[0]],20000*M⟩
def raw (i : Slot) : Box := ⟨[[digits i]],3⟩
def nunc : Box := ⟨[[M/2789]],1⟩

theorem singleton {x : ℝ} {a b : ℤ} (h : |(a:ℝ)-(M:ℝ)*x| ≤ b) :
    (⟨[[a]],b⟩ : Box).Within 0 0 x := by
  simpa [Box.Within,Bi.eval,Tangency.IntPoly.eval] using h
theorem large {x : ℝ} (h : |x| ≤ 20000) : wide.Within 0 0 x := by
  apply singleton
  rw [Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos Mreal,Int.cast_mul,Int.cast_ofNat,mul_comm]
  exact mul_le_mul_of_nonneg_right h Mreal.le
theorem bare (i : Slot) {x : ℝ} (h : |x-(center i:ℝ)| ≤ Clear.dec 380) :
    (raw i).Within 0 0 x := by
  apply singleton
  have hh := mul_le_mul_of_nonneg_left h Mreal.le
  have hz : (M:ℝ)*Clear.dec 380 = 1 := by
    rw [Mval,Clear.dec,one_div_pow,mul_one_div_cancel (pow_ne_zero _ (by norm_num))]
  rw [hz,←abs_of_pos Mreal,←abs_mul,mul_sub,abs_sub_comm] at hh
  exact (abs_sub_le _ ((M:ℝ)*(center i:ℝ)) _).trans (by push_cast;linarith only [hh,enclosed i])

theorem pinned (i : Slot) : (raw i).Within 0 0 (center i:ℝ) := bare i (by
  rw [sub_self,abs_zero]; exact (Clear.dec_pos _).le)
theorem tiny {x : ℝ} (hh : |x| ≤ Clear.dec 380) : (Box.const 0).Within 0 0 x := by
  apply Box.const_ok
  rw [Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos Mreal]
  have he := mul_le_mul_of_nonneg_left hh Mreal.le
  rw [Mval,Clear.dec,one_div_pow,mul_one_div_cancel (pow_ne_zero _ (by norm_num))] at he
  rw [Mval];exact he.trans (by norm_num)
theorem inv_ok : nunc.Within 0 0 (Data.nu:ℝ) := by
  apply singleton
  rw [nu_real]
  have h : |(↑(M/2789):ℚ) - (M:ℚ)*(1/2789)| ≤ 1 := by decide +kernel
  have he := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at he
  simpa only [Int.cast_one] using he

inductive Extra where
  | base (j : Slot)
  | uU | uW | r0 | r1 | r2 | s0 | s1 | s2 | eps | sig | nu | half
def step (b : Bool) := if b then Cap77.eps else 0
def sig (b : Bool) := if b then Cap77.sigma else 0

def num (b : Bool) : Extra → ℝ
  | .base j => center j
  | .uU => Data.uU
  | .uW => Data.uW
  | .r0 => Data.r0
  | .r1 => Data.r1
  | .r2 => Data.r2
  | .s0 => Data.s0
  | .s1 => Data.s1
  | .s2 => Data.s2
  | .eps => step b
  | .sig => sig b
  | .nu => (Data.nu:ℝ)
  | .half => 1/2

def enc : Extra → Box
  | .base j => raw j
  | .eps | .sig => Box.const 0
  | .nu => nunc
  | .half => ⟨[[M/2]],0⟩
  | _ => wide

theorem numbers (i : Extra) (b : Bool) : (enc i).Within 0 0 (num b i) := by
  have hh (j : ℚ) (hj : |j| ≤ 20000) : wide.Within 0 0 (j:ℝ) := large (by exact_mod_cast hj)
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := Data.correction_sizes
  cases i
  case base j => exact pinned j
  case uU => exact hh _ (Data.uU_size.trans (by norm_num))
  case uW => exact hh _ (Data.uW_size.trans (by norm_num))
  case r0 => exact hh _ h₀
  case r1 => exact hh _ h₁
  case r2 => exact hh _ h₂
  case s0 => exact hh _ h₃
  case s1 => exact hh _ h₄
  case s2 => exact hh _ h₅
  case nu => exact inv_ok
  case half =>
    apply singleton
    have h : |(↑(M/2):ℚ)-(M:ℚ)*(1/2)| ≤ 0 := by decide +kernel
    have he := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at he
    simpa only [num, Int.cast_zero] using he
  case eps =>
    apply tiny
    cases b <;> simp only [num,step,Bool.false_eq_true,if_false,if_true,abs_zero,abs_of_pos Cap77.eps_pos]
    · exact (Clear.dec_pos _).le
    · exact Clear.eps_le (by decide)
  case sig =>
    apply tiny
    cases b <;> simp only [num,sig,Bool.false_eq_true,if_false,if_true,abs_zero,abs_of_pos Cap77.sigma_pos]
    · exact (Clear.dec_pos _).le
    · exact Cap77.sigma_le.trans (Clear.eps_le (by decide))

end Tau

end
end Quartic77.Upper
