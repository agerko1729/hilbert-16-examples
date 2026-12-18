import Quartic77.Model.Proposal
import Quartic77.ConcreteBounds
import Quartic77.Flow.Definitions

/-! # Matching the numerical lattice to the fixed field -/

namespace Quartic77.Chord
set_option exponentiation.threshold 512
open Fixed

def center : Slot → ℚ
  | .x => Input.xi
  | .y => -Input.d
  | .c => Data.c
  | .e => Data.e
  | .p => Data.p
  | .q => Data.q
  | .a0 => Data.a0
  | .a1 => Data.a1
  | .a5 => Data.a5
  | .a3 => Data.a3
  | .a4 => Data.a4
  | .g => Data.g
  | .t0 => Data.t0
  | .t1 => Data.t1
  | .t3 => Data.t3
  | .t5 => Data.t5

def approx : Slot → ℚ
  | .x => Input.xi
  | .y => -Input.d
  | .c => Concrete.c
  | .e => Concrete.e
  | .p => Input.p
  | .q => Input.q
  | .a0 => Input.a0
  | .a1 => Input.a1
  | .a5 => Input.a5
  | .a3 => Input.a3
  | .a4 => Input.a4
  | .g => Input.g
  | .t0 => Input.t0
  | .t1 => Input.t1
  | .t3 => Input.t3
  | .t5 => Input.t5

def digits : Slot → ℤ
  | .x => Proposal.xi
  | .y => -Proposal.d
  | .c => Proposal.c
  | .e => Proposal.e
  | .p => Proposal.p
  | .q => Proposal.q
  | .a0 => Proposal.a0
  | .a1 => Proposal.a1
  | .a5 => Proposal.a5
  | .a3 => Proposal.a3
  | .a4 => Proposal.a4
  | .g => Proposal.g
  | .t0 => Proposal.t0
  | .t1 => Proposal.t1
  | .t3 => Proposal.t3
  | .t5 => Proposal.t5

set_option maxRecDepth 8192 in
theorem rounds (i : Slot) : |(digits i : ℚ) - (M:ℚ)*approx i| ≤ 1 := by
  cases i <;> decide +kernel

theorem nearby (i : Slot) : |center i - approx i| ≤ 1/10^390 := by
  have hp : (1:ℚ)/10^400 ≤ 1/10^390 := by norm_num
  have he {a b : ℚ} (he : a = b) : |a-b| ≤ 1/10^390 := by
    rw [he,sub_self,abs_zero]
    positivity
  cases i
  case p => exact Concrete.p_near.le.trans hp
  case q => exact Concrete.q_near.le.trans hp
  case t0 => exact Concrete.t0_near
  all_goals exact he rfl

theorem enclosed (i : Slot) : |(digits i:ℝ) - (M:ℝ)*(center i:ℝ)| ≤ 2 := by
  have h : |(digits i:ℝ) - (M:ℝ)*(approx i:ℝ)| ≤ 1 := by exact_mod_cast rounds i
  have h' : |(center i:ℝ) - (approx i:ℝ)| ≤ 1/10^390 := by
    have hz : (↑|center i - approx i|:ℝ) ≤ ((1/10^390 : ℚ):ℝ) :=
      Rat.cast_le.mpr (nearby i)
    push_cast at hz
    exact hz
  have hm := mul_le_mul_of_nonneg_left h' Mreal.le
  have ht : (M:ℝ)*(1/10^390) ≤ 1 := by rw [Mval]; norm_num
  rw [show (digits i:ℝ)-(M:ℝ)*(center i:ℝ) =
    ((digits i:ℝ)-(M:ℝ)*(approx i:ℝ))+(M:ℝ)*((approx i:ℝ)-(center i:ℝ)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos Mreal,abs_sub_comm (approx i:ℝ)]
  linarith only [h,hm,ht]

noncomputable def inputs (x y : ℝ) : Slot → ℝ
  | .x => x
  | .y => y
  | i => center i

noncomputable def u (x : ℝ) := 10^8 * (x - (Input.xi:ℝ))
noncomputable def v (y : ℝ) := 10^15 * (y + (Input.d:ℝ))

theorem inputs_ok (x y : ℝ) (i : Slot) :
    (Proposal.boxes i).Within (u x) (v y) (inputs x y i) := by
  have h := enclosed i
  cases i
  case x =>
    change |(Proposal.xi:ℝ) - (M:ℝ)*(Input.xi:ℝ)| ≤ 2 at h
    simp only [Box.Within,Proposal.boxes,Bi.eval,Tangency.IntPoly.eval,mul_zero,add_zero,inputs,
      Int.cast_pow, Int.cast_ofNat]
    rw [show (Proposal.xi:ℝ)+u x*10^372-(M:ℝ)*x =
      (Proposal.xi:ℝ)-(M:ℝ)*(Input.xi:ℝ) by rw [u,Mval]; ring]
    exact h
  case y =>
    change |(↑(-Proposal.d):ℝ) - (M:ℝ)*(↑(-Input.d):ℝ)| ≤ 2 at h
    simp only [Box.Within,Proposal.boxes,Bi.eval,Tangency.IntPoly.eval,mul_zero,add_zero,inputs,
      Int.cast_pow, Int.cast_ofNat]
    rw [show (↑(-Proposal.d):ℝ)+v y*10^365-(M:ℝ)*y =
      (↑(-Proposal.d):ℝ)-(M:ℝ)*(↑(-Input.d):ℝ) by rw [Rat.cast_neg,v,Mval]; ring]
    exact h
  all_goals exact Box.const_ok h

end Quartic77.Chord
