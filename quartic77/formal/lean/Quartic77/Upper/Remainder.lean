import Quartic77.Upper.Cost
import Quartic77.Upper.Passage

/-! Integrated error outside the regular passage. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear MeasureTheory
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
local notation "d" => (Fixed.Data.d:ℝ)
def col (b : Bool) (t : ℝ) := dens (root b) (l.x t) * |(l.V t).1|
def row (t : ℝ) := dens (-d) (l.y t) * |(l.V t).2|
def fee (t : ℝ) := l.col false t + l.col true t + l.row t

theorem col_c (b : Bool) : Continuous (l.col b) :=
  ((dc _).comp l.toLoop.continuous.fst).mul l.cont.fst.abs
theorem row_c : Continuous l.row :=
  ((dc _).comp l.toLoop.continuous.snd).mul l.cont.snd.abs
theorem fee_c : Continuous l.fee := ((l.col_c false).add (l.col_c true)).add l.row_c
theorem fee_nn (t : ℝ) : 0 ≤ l.fee t :=
  add_nonneg (add_nonneg (mul_nonneg (dp _ _).le (abs_nonneg _)) (mul_nonneg (dp _ _).le (abs_nonneg _)))
    (mul_nonneg (dp _ _).le (abs_nonneg _))
theorem entire : (∫ t in (0:ℝ)..l.T, l.fee t) ≤ 15000000 := by
  have dh : |-d| ≤ 2 := by rw [abs_le];constructor <;> linarith only [Fixed.Chart.d_bounds.1,Fixed.Chart.d_bounds.2]
  have hc (b : Bool) : (∫ t in (0:ℝ)..l.T, l.col b t) ≤ 5000000 :=
    log_total l.few_x l.cont.fst (fun t => first_der (l.der t)) l.pos (fun t => (l.inside t).left) (root_b b)
  have hr : (∫ t in (0:ℝ)..l.T, l.row t) ≤ 5000000 :=
    log_total l.few_y l.cont.snd (fun t => second_der (l.der t)) l.pos (fun t => (l.inside t).right) dh
  have h₁ := (l.col_c false).intervalIntegrable (μ:=volume) 0 l.T
  have h₂ := (l.col_c true).intervalIntegrable (μ:=volume) 0 l.T
  unfold fee
  rw [intervalIntegral.integral_add (h₁.add h₂) (l.row_c.intervalIntegrable _ _),
    intervalIntegral.integral_add h₁ h₂]
  linarith only [hc false,hc true,hr]

theorem rest (hl : l.small) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l.T)
    (hg : ∀ t ∈ Icc a b, l.gate t ≤ 0) : |∫ t in a..b, l.Rerr t| ≤ 10^14*cut := by
  have he (t : ℝ) (ht : t ∈ Icc a b) : |l.Rerr t| ≤ 3000000*cut*l.fee t := by
    have h := hg t ht
    rw [gate,min_le_iff,sub_nonpos,sub_nonpos] at h
    exact rest_upper (hl t) (l.inside t) (l.off t) h _ _
  have hu := intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ l.fee_nn)
    (l.fee_c.intervalIntegrable (μ:=volume) 0 l.T)
  have hc : Continuous (fun t => 3000000*cut*l.fee t) := continuous_const.mul l.fee_c
  have hv := intervalIntegral.integral_mono_on hab (l.Rerr_c.abs.intervalIntegrable (μ:=volume) _ _)
    (hc.intervalIntegrable _ _) he
  rw [intervalIntegral.integral_const_mul] at hv
  have hm := (intervalIntegral.abs_integral_le_integral_abs hab).trans hv
  have hh := mul_le_mul_of_nonneg_left (hu.trans l.entire) cut_pos.le
  linarith only [hm,hh,cut_pos]

theorem main_bound (hl : l.small) (p : l.Passage) :
    |∫ t in p.a..p.b, l.Rerr t| ≤ 2*10^14*cut := by
  have h₁ := l.rest hl le_rfl p.lo.le (p.ab.trans p.hi).le p.rest₁
  have h₂ := l.rest hl (p.lo.trans p.ab).le p.hi.le le_rfl p.rest₂
  have H (x y z : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (l.Rerr_c.intervalIntegrable (μ:=volume) x y) (l.Rerr_c.intervalIntegrable y z)
  have h₃ := l.vanishes
  rw [←H 0 p.a l.T,←H p.a p.b l.T] at h₃
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃]
end ChartLoop

end
end Quartic77.Upper
