import Quartic75.Exterior.ARData

/-! # Recovery of both axis roots from a point on an annular level -/
namespace RingChord
open Quartic75
open Dyadic.ChordForm (wallU wallW delta height)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F t u w : ℝ}

theorem C_bounds (i : Bool) : 1 ≤ C i ∧ C i ≤ 13 := by
  cases i
  · change 1 ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ 13
    constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]
  · change 1 ≤ (Data.q:ℝ) ∧ (Data.q:ℝ) ≤ 13
    constructor <;> linarith only [Chart.q_bounds.1,Chart.q_bounds.2]

theorem Edge.sign {z k : ℝ} (he : Edge b z k) (hz : 0 < z) (hk : 0 < k) (i : Bool) :
    if b then 0 < C i*z-Chart.m*k else C i*z-Chart.m*k < 0 := by
  cases b
  · change z < 6/1000 ∧ 18/1000 < k at he
    change C i*z-Chart.m*k < 0
    have ht := mul_le_mul_of_nonneg_right (C_bounds i).2 hz.le
    have hu := mul_le_mul_of_nonneg_right Chart.m_bounds.1.le hk.le
    linarith only [ht,hu,he.1,he.2]
  · change 6/1000 < z ∧ k < 1/10^30 at he
    change 0 < C i*z-Chart.m*k
    have ht := mul_le_mul_of_nonneg_right (C_bounds i).1 hz.le
    have hu := mul_le_mul_of_nonneg_right Chart.m_bounds.2.le hk.le
    linarith only [ht,hu,he.1,he.2]

theorem point_root (i : Bool) (hp : 0 < Aux.Q u w) (hn : Aux.K u w < 0)
    (hf : height u w = F) (he : Edge b (Aux.Q u w) (-Aux.K u w)) :
    Root b i F (if i then u else w) (Aux.Q u w) := by
  refine ⟨hp,?_,?_⟩
  · rw [kAt_eq hn hf]
    cases i <;> simp only [C,d,Bool.false_eq_true,if_false,if_true,Aux.Q,Aux.K,delta] <;> ring
  · rw [kAt_eq hn hf]
    exact he.sign hp (neg_pos.mpr hn) i

theorem Hit.root (ht : Hit b j F t) (i : Bool) : Root b i F (X i t) (Q t) := by
  have hg := point_root (u:=wallU t) (w:=wallW t) i ht.pos ht.neg ht.level ht.edge
  cases i <;> exact hg

theorem power (F : ℝ) {z : ℝ} (hz : 0 < z) : z^Chart.m*kAt F z = weight F := by
  rw [Real.rpow_def_of_pos hz,kAt,← Real.exp_add,weight]
  congr 1
  ring

theorem Hit.kAt_eq (ht : Hit b j F t) : kAt F (Q t) = -K t :=
  Peak75.Nominal.kAt_eq ht.neg ht.level

theorem Hit.power (ht : Hit b j F t) : (Q t)^Chart.m*(-K t) = weight F := by
  rw [← ht.kAt_eq]
  exact RingChord.power F ht.pos

end
end RingChord

