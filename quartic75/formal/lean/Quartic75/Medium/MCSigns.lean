import Quartic75.Medium.MCSignBase
import Quartic75.Medium.MCOrder
import Quartic75.Medium.MCVerify0
import Quartic75.Medium.MCVerify1
import Quartic75.Medium.MCVerify2
import Quartic75.Medium.MCVerify3
import Quartic75.Medium.MCVerify4
import Quartic75.Medium.MCVerify5
import Quartic75.Medium.MCVerify6
import Quartic75.Medium.MCVerify7

/-! # Four verified brackets for the actual chord test of the fixed input -/
namespace MidChord
noncomputable section
open Check Poly Poly.Model
set_option autoImplicit false
set_option exponentiation.threshold 300

private theorem sign0 : 1/10^192 < (1:ℝ)*I (val b0) := by
  have h := valid0.signed (j:=(1:ℤ)) left0 right0 (by norm_num) integer0
  simpa only [sample0,Int.cast_neg,Int.cast_one] using h

private theorem sign1 : 1/10^192 < (-1:ℝ)*I (val b1) := by
  have h := valid1.signed (j:=(-1:ℤ)) left1 right1 (by norm_num) integer1
  simpa only [sample1,Int.cast_neg,Int.cast_one] using h

private theorem sign2 : 1/10^192 < (-1:ℝ)*I (val b2) := by
  have h := valid2.signed (j:=(-1:ℤ)) left2 right2 (by norm_num) integer2
  simpa only [sample2,Int.cast_neg,Int.cast_one] using h

private theorem sign3 : 1/10^192 < (1:ℝ)*I (val b3) := by
  have h := valid3.signed (j:=(1:ℤ)) left3 right3 (by norm_num) integer3
  simpa only [sample3,Int.cast_neg,Int.cast_one] using h

private theorem sign4 : 1/10^192 < (1:ℝ)*I (val b4) := by
  have h := valid4.signed (j:=(1:ℤ)) left4 right4 (by norm_num) integer4
  simpa only [sample4,Int.cast_neg,Int.cast_one] using h

private theorem sign5 : 1/10^192 < (-1:ℝ)*I (val b5) := by
  have h := valid5.signed (j:=(-1:ℤ)) left5 right5 (by norm_num) integer5
  simpa only [sample5,Int.cast_neg,Int.cast_one] using h

private theorem sign6 : 1/10^192 < (-1:ℝ)*I (val b6) := by
  have h := valid6.signed (j:=(-1:ℤ)) left6 right6 (by norm_num) integer6
  simpa only [sample6,Int.cast_neg,Int.cast_one] using h

private theorem sign7 : 1/10^192 < (1:ℝ)*I (val b7) := by
  have h := valid7.signed (j:=(1:ℤ)) left7 right7 (by norm_num) integer7
  simpa only [sample7,Int.cast_neg,Int.cast_one] using h

def brackets : Brackets where
  lo := lo
  hi := hi
  sign := direction
  abs_sign := abs_sign
  mem_lo := mem_lo
  mem_hi := mem_hi
  ordered := ordered
  separated := fun h => separated h
  width := width
  neg j := by
    fin_cases j
    · change (-1:ℝ)*I (val b0) < -(1/10^192)
      linarith only [sign0]
    · change (1:ℝ)*I (val b2) < -(1/10^192)
      linarith only [sign2]
    · change (-1:ℝ)*I (val b4) < -(1/10^192)
      linarith only [sign4]
    · change (1:ℝ)*I (val b6) < -(1/10^192)
      linarith only [sign6]
  pos j := by
    fin_cases j
    · exact sign1
    · exact sign3
    · exact sign5
    · exact sign7

#print axioms brackets
end
end MidChord
