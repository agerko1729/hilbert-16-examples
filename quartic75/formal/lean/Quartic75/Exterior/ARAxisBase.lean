import Quartic75.Exterior.ARData

/-! # The annular equation has at most one root on each branch -/
namespace RingChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {inner i : Bool} {F s z w : ℝ}

namespace Root

theorem nonzero (h : Root inner i F s z) : C i*z-Chart.m*kAt F z ≠ 0 := by
  cases inner
  · exact ne_of_lt h.sign
  · exact ne_of_gt h.sign

theorem axis_slope (i : Bool) (F : ℝ) (hz : 0 < z) :
    HasDerivAt (fun x => C i*x+kAt F x) ((C i*z-Chart.m*kAt F z)/z) z := by
  have h := (((Real.hasDerivAt_log hz.ne').const_sub F).const_mul Chart.m).exp
  apply (((hasDerivAt_id' z).const_mul (C i)).add h).congr_deriv
  unfold kAt
  field_simp
  ring

private theorem increasing (i : Bool) (F : ℝ) (hz : 0 < z) (h : z ≤ w) :
    C i*z-Chart.m*kAt F z ≤ C i*w-Chart.m*kAt F w := by
  have hk : kAt F w ≤ kAt F z := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hz h) _) Chart.m_pos.le)
  exact sub_le_sub (mul_le_mul_of_nonneg_left h (LowChord.C_pos i).le)
    (mul_le_mul_of_nonneg_left hk Chart.m_pos.le)

private theorem not_lt (a : Root inner i F s z) (b : Root inner i F s w) : ¬ z < w := by
  intro h
  have hc : ContinuousOn (fun x => C i*x+kAt F x) (Icc z w) :=
    fun _ hx => (axis_slope i F (a.pos.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_zero h hc (a.eqn.trans b.eqn.symm)
  have hp := a.pos.trans hx.1
  rw [(axis_slope i F hp).deriv,div_eq_zero_iff] at he
  have hn := he.resolve_right hp.ne'
  cases inner
  · have hd : C i*w-Chart.m*kAt F w < 0 := b.sign
    linarith only [hn,hd,increasing i F hp hx.2.le]
  · have hd : 0 < C i*z-Chart.m*kAt F z := a.sign
    linarith only [hn,hd,increasing i F a.pos hx.1.le]

theorem unique (a : Root inner i F s z) (b : Root inner i F s w) : z = w :=
  le_antisymm (le_of_not_gt (not_lt b a)) (le_of_not_gt (not_lt a b))

theorem eq (h : Root inner i F s z) : Z inner i F s = z :=
  unique (Classical.epsilon_spec (p:=Root inner i F s) ⟨z,h⟩) h

#print axioms eq
end Root
end
end RingChord
