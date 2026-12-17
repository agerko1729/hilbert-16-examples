import Quartic77.Full.FOPhysicalRay
import Quartic77.Flow.Base

/-! # Nominal and physical energy of a full central oval -/
namespace Full77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false

private theorem small : 10^52*eps ≤ tiny := by
  have hp := eps_small.le.trans (pow_le_pow_of_le_one tiny_pos.le
    (tiny_small.trans (by norm_num)) (by decide : 2 ≤ 10))
  have he := mul_le_mul_of_nonneg_right (tiny_le 52 (by decide)) tiny_pos.le
  linarith only [hp,he]

private theorem log_gap {x y : ℝ} (hx : 1/20 ≤ x) (hy : 1/20 ≤ y) :
    Real.log x-Real.log y ≤ 20*|x-y| := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hq : 0 < y := lt_of_lt_of_le (by norm_num) hy
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [show x/y-1 = (x-y)/y by field_simp,div_le_iff₀ hq]
  linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_right hy (abs_nonneg (x-y))]

private theorem shift_size {u w : ℝ} (hu : |u| ≤ 1) (hw : |w| ≤ 1) :
    |Aux.shift u w| ≤ 200 := by
  unfold Aux.shift
  have he := abs_add_le ((Data.uU:ℝ)*u) ((Data.uW:ℝ)*w)
  rw [abs_mul,abs_mul] at he
  have h₁ := mul_le_mul Cap77.Geom.uU hu (abs_nonneg u) (by norm_num)
  have h₂ := mul_le_mul Cap77.Geom.uW hw (abs_nonneg w) (by norm_num)
  exact he.trans (by linarith only [h₁,h₂])

private theorem log_clear {v : ℝ} (hl : 1/10^51 ≤ v) (hu : v ≤ 2) :
    |Real.log v| ≤ 10^51 := by
  have hp : 0 < v := lt_of_lt_of_le (by norm_num) hl
  have ha : v⁻¹ ≤ 10^51 := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [hl]
  rw [abs_le]
  constructor <;> linarith only [Real.one_sub_inv_le_log_of_pos hp,Real.log_le_sub_one_of_pos hp,ha,hu]

theorem chart_accuracy {X Y : ℝ} (hq : 0 < Chart.Q X Y) (hk : 7/100 < Chart.K X Y)
    (hl : 1/10^51 ≤ Aux.L Y) :
    |Chart.energy (Aux.fromPlane (X,Y)) - Quartic77.Fixed.Dyadic.ChordForm.height (Aux.U X Y) (Aux.W X Y)| ≤ tiny := by
  have hp : 0 < Aux.L Y := lt_of_lt_of_le (by norm_num) hl
  have hl' : Aux.L Y ≤ 2 := by
    rw [Chart.Q_formula] at hq
    change Y+d ≤ 2
    have he : Y ≤ 1 := by nlinarith only [hq,sq_nonneg X]
    linarith only [he,d_sharp.2]
  have hr := log_clear hl hl'
  let k := Chart.K X Y
  let b := Chart.Kstar X Y
  change 7/100 < k at hk
  change 0 < 1-(Aux.U X Y)^2-(Aux.W X Y)^2 at hq
  have hu : |Aux.U X Y| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hq,sq_nonneg (Aux.W X Y)]
  have hw : |Aux.W X Y| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hq,sq_nonneg (Aux.U X Y)]
  have hc : |b-k| ≤ eps*200 := by
    change |k+eps*Aux.shift (Aux.U X Y) (Aux.W X Y)-k| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos eps_pos]
    exact mul_le_mul_of_nonneg_left (shift_size hu hw) eps_pos.le
  have hb : 1/20 ≤ b := by linarith only [(abs_le.mp hc).1,hk,small,tiny_small]
  have hk' : 1/20 ≤ k := by linarith only [hk]
  have ha := log_gap hb hk'
  have hd := log_gap hk' hb
  rw [abs_sub_comm] at hd
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  have he : |(Real.log b-Real.log k)/Chart.m| ≤ 4000*eps := by
    rw [abs_div,abs_of_pos Chart.m_pos]
    refine (div_le_self (abs_nonneg _) hm).trans ?_
    rw [abs_le]
    constructor <;> linarith only [ha,hd,hc]
  have hf : |eps*Real.log (Aux.L Y)| ≤ eps*10^51 := by
    rw [abs_mul,abs_of_pos eps_pos]
    exact mul_le_mul_of_nonneg_left hr eps_pos.le
  have hg : Chart.energy (Aux.fromPlane (X,Y))-Quartic77.Fixed.Dyadic.ChordForm.height (Aux.U X Y) (Aux.W X Y) =
      (Real.log b-Real.log k)/Chart.m+eps*Real.log (Aux.L Y) := by
    rw [Chart.energy,Aux.energy,Aux.to_from (X,Y) hp.ne',Aux.fstar,Quartic77.Fixed.Dyadic.ChordForm.height]
    change Real.log (Chart.Q X Y)+(Data.nu:ℝ)*Real.log |b| + eps*Real.log |Aux.L Y| -
      (Real.log (Chart.Q X Y)+Real.log k/Chart.m) = _
    simp only [Real.log_abs,Data.nu,Chart.m,Rat.cast_div,Rat.cast_one]
    ring
  rw [hg]
  exact (abs_add_le _ _).trans ((add_le_add he hf).trans (by linarith only [small,eps_pos]))

#print axioms chart_accuracy
end
end Full77.Physical
