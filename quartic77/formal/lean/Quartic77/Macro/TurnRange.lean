import Quartic77.Macro.TurnIntegral
import Quartic77.Macro.TurnLeg
import Quartic77.Exterior.Wall

/-! # A regular form for the test at intermediate and late heights -/
namespace Low77.Turn
open Quartic77.Fixed Set
noncomputable section
variable {F s : ℝ}
local notation "δ" => d false
local notation "p" => C false
local notation "q" => C true

structure Regular (F : ℝ) : Prop where
  high : High F
  west : Xj F false true ≤ -(1/100:ℝ)

theorem Regular.z_low (h : Regular F) (hs : |s| ≤ y F true) :
    1/100 ≤ z F s := (le_trans (by norm_num) h.high.ql).trans (h.high.span.over hs)

theorem Regular.mag_low (h : Regular F) (hs : |s| ≤ y F true) (i : Bool) :
    1/100 ≤ mag i F s := by
  have hb := h.high.span.interior hs
  have hg := h.high.span.good
  apply (sq_le_sq₀ (by norm_num) (hb.pos i).le).mp
  apply le_of_mul_le_mul_left _ Mid.d_pos
  cases i
  · rw [hb.wsq]
    have hz := h.high.span.over hs
    have hk : kap F s ≤ Kj F true := by
      rw [hb.k_top hg]
      have h₁ : 0 < Qj F true := (hg.pos true).1
      have hc := pow_le_one₀ (n:=2789) (div_nonneg h₁.le hb.zpos.le)
        ((div_le_one hb.zpos).mpr hz)
      exact mul_le_of_le_one_right (hg.pos true).2.le hc
    have he : p*Qj F true - Kj F true = p-1 + δ*(Xj F false true)^2 := wall_conic false _
    have hx : 1/100 ≤ -Xj F false true := by linarith only [h.west]
    have hh := pow_le_pow_left₀ (by norm_num) hx 2
    rw [neg_sq] at hh
    linarith only [mul_le_mul_of_nonneg_left hh Mid.d_pos.le,
      mul_le_mul_of_nonneg_left hz (C_pos false).le,he,hk]
  · rw [hb.vsq]
    have hd : δ ≤ 12 := by
      change (Data.q:ℝ) - Data.p ≤ 12
      linarith only [Mid.p_range.1,Mid.q_range.2]
    have hc := mul_le_mul (Mid.C_one true) (h.high.ql.trans (Q_le hg true))
      (by norm_num) (C_pos true).le
    linarith only [hc,hd,mul_nonneg hb.kpos.le (geo_nn 2789 hb.npos.le)]

def side (F : ℝ) := core (x true F) / (Qj F true*Kj F true)
def head (F : ℝ) := (Data.g:ℝ)/Qj F false - (Data.g:ℝ)/Qj F true
def testV (F : ℝ) := diff cut F + side F - (∫ s in (0:ℝ)..1, leg F s) + arc true F
def testS (F : ℝ) := diff cut F + head F + arc false F

theorem Regular.testV (h : Regular F) : |test F - Turn.testV F| ≤ 2/10^44 := by
  have hc := abs_le.mp h.high.end_shift
  have hr := abs_le.mp h.high.ref_small
  rw [h.high.span.value,Turn.testV,←begin_shift h.high.span.good,side,abs_le]
  constructor <;> linarith only [hc.1,hc.2,hr.1,hr.2]

theorem Regular.testS (h : Regular F) : deriv test F = 2789*(Turn.testS F - test F) := by
  rw [h.high.span.slope,Turn.testS,head,Chart.m_eq]
  unfold diff Qj
  ring

end
end Low77.Turn
