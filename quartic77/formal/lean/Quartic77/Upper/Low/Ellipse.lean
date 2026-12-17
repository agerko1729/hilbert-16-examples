import Quartic77.Upper.Low.Pressure

/-! # Flux primitives at zero exterior mass -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (P B C weight)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {i : Bool} {x y s z F : ℝ}

def rad0 (i : Bool) (z : ℝ) := if i then (q*(1-z)-1)/delta else (1-p+p*z)/delta
def radic (i : Bool) (z : ℝ) := Real.sqrt (rad0 i z)
def mean (i : Bool) (z : ℝ) := radic i z*flux i z
def int0 (i : Bool) (z : ℝ) := ∫ t in B i 0..z, mean i t

theorem zeroU : B true 0 = Peak77.Whole.A := by
  rw [Low77.B_eq]
  change (q-1+-delta*0^2)/q = 1-1/q
  field_simp [Peak77.Coords.q_pos.ne']
  ring

theorem pq : (1:ℝ) ≤ p ∧ p ≤ 102/100 ∧ 10 ≤ q ∧ q ≤ 11 := by
  have hl := Low77.Fine.pF.range 100 102 100 (by decide +kernel)
  have hu := Low77.Fine.qF.range 10 11 1 (by decide +kernel)
  push_cast at hl hu
  change 100/100 ≤ p ∧ p ≤ 102/100 at hl
  change 10/1 ≤ q ∧ q ≤ 11/1 at hu
  exact ⟨by linarith only [hl.1],hl.2,by linarith only [hu.1],by linarith only [hu.2]⟩

theorem gap : (9:ℝ) ≤ delta ∧ delta ≤ 10 := by
  have h := (Low77.Fine.qF.sub Low77.Fine.pF).range 9 10 1 (by decide +kernel)
  push_cast at h
  change 9 ≤ (Data.q:ℝ)-(Data.p:ℝ) ∧ (Data.q:ℝ)-(Data.p:ℝ) ≤ 10
  constructor <;>linarith only [h.1,h.2]

theorem starts : 9046/10000 ≤ B true 0 ∧ B true 0 ≤ 905/1000 ∧
    1304/100000 ≤ B false 0 ∧ B false 0 ≤ 1305/100000 := by
  have hq := Low77.Fine.qF.range 104915302 104915303 (10^7) (by decide +kernel)
  have hp := Low77.Fine.pF.range 10132168 10132169 (10^7) (by decide +kernel)
  push_cast at hq hp
  have qp : 0 < q := Peak77.Coords.q_pos
  have pp : 0 < p := by linarith only [pq.1]
  rw [Low77.B_eq,Low77.B_eq]
  change _ ≤ (q-1+ -delta*0^2)/q ∧ (q-1+ -delta*0^2)/q ≤ _ ∧
    _ ≤ (p-1+delta*0^2)/p ∧ (p-1+delta*0^2)/p ≤ _
  rw [le_div_iff₀ qp,div_le_iff₀ qp,le_div_iff₀ pp,div_le_iff₀ pp]
  change 104915302/10000000 ≤ q ∧ q ≤ 104915303/10000000 at hq
  change 10132168/10000000 ≤ p ∧ p ≤ 10132169/10000000 at hp
  repeat' constructor
  all_goals linarith only [hq.1,hq.2,hp.1,hp.2]

theorem rad_zero (i : Bool) (z : ℝ) :
    rad0 i z = C i*(z-B i 0)/Low77.d i := by
  rw [Low77.B_eq]
  cases i <;> simp only [rad0,C,Low77.d,Bool.false_eq_true,if_false,if_true]
  · change _ = p*(z-(p-1+delta*0^2)/p)/delta
    have hp : p ≠ 0 := by linarith only [pq.1]
    field_simp
    ring
  · change _ = q*(z-(q-1+-delta*0^2)/q)/(-delta)
    have hp := Peak77.Coords.q_pos.ne'
    field_simp
    ring

theorem radB (i : Bool) (s : ℝ) : rad0 i (B i s) = s^2 := by
  rw [rad_zero,Low77.B_eq,Low77.B_eq]
  have hp := (Low77.C_pos i).ne'
  have hd : Low77.d i ≠ 0 := by
    cases i
    · exact delta_pos.ne'
    · exact neg_ne_zero.mpr delta_pos.ne'
  field_simp
  ring

theorem at_B (i : Bool) (hs : 0 ≤ s) : radic i (B i s) = s := by
  rw [radic,radB,Real.sqrt_sq hs]

theorem mean_c (i : Bool) : Continuous (mean i) := by
  apply Continuous.mul _ (flux_c i)
  unfold radic rad0
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;>fun_prop

theorem int0_has (i : Bool) (z : ℝ) : HasDerivAt (int0 i) (mean i z) z :=
  intervalIntegral.integral_hasDerivAt_right ((mean_c i).intervalIntegrable _ _)
    (mean_c i).stronglyMeasurable.stronglyMeasurableAtFilter (mean_c i).continuousAt

theorem int0_diff (i : Bool) (x y : ℝ) : int0 i y - int0 i x = ∫ z in x..y, mean i z := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => int0_has i z) ((mean_c i).intervalIntegrable _ _)).symm

theorem integral_B (i : Bool) (hs : 0 ≤ s) (hz : 0 < B i s) :
    int0 i (B i s) = s*P i (B i s) - ∫ t in 0..s, P i (B i t) := by
  let f := fun t => t*P i (B i t)-int0 i (B i t)
  have hp (z : ℝ) (hm : z ∈ Icc 0 s) : 0 < B i z := by
    have h := pow_le_pow_left₀ hm.1 hm.2 2
    cases i
    · refine (lt_of_lt_of_le (by norm_num) starts.2.2.1).trans_le ?_
      rw [Low77.B_eq,Low77.B_eq]
      apply div_le_div_of_nonneg_right _ (Low77.C_pos false).le
      have he : 0 ≤ Low77.d false := delta_pos.le
      linarith only [mul_nonneg he (sq_nonneg z)]
    · refine hz.trans_le ?_
      rw [Low77.B_eq,Low77.B_eq]
      apply div_le_div_of_nonneg_right _ (Low77.C_pos true).le
      exact add_le_add_right (mul_le_mul_of_nonpos_left h (show Low77.d true ≤ 0 from neg_nonpos.mpr delta_pos.le)) _
  have hd (z : ℝ) (hm : z ∈ uIcc 0 s) : HasDerivAt f (P i (B i z)) z := by
    rw [uIcc_of_le hs] at hm
    have e := Low77.B_der i z
    apply (((hasDerivAt_id' z).mul ((P_has i (hp z hm)).comp z e)).sub
      ((int0_has i (B i z)).comp z e)).congr_deriv
    simp only [Function.comp_apply,mean,at_B i hm.1]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Low77.P_cont i).comp (Low77.B_cont i)).intervalIntegrable _ _)
  have hv : f 0 = 0 := by simp [f,int0]
  rw [hv] at he
  unfold f at he
  linarith only [he]

end
end Lower77.Low
