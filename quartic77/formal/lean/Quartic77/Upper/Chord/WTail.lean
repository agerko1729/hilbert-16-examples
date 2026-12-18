import Quartic77.Upper.Chord.WArc

/-! # Lower bounds on the mass of the last W arc -/
namespace Low77.Last
open Set West Turn MeasureTheory
noncomputable section
variable {F : ℝ}

theorem EndBand.W (h : EndBand F) : 270000-Mid.Prim.V (w F 0) ≤ total A false F := by
  let r := -X false (x false F)
  have hr : 308/1000 ≤ r := by unfold r;linarith only [(Mid.w_minus h.loc).1]
  have h₁ := intervalIntegral.integral_nonneg_of_forall (μ:=volume) h.endX.2
    (fun s => (Apos F s).le)
  rw [total,split (As_cont false F) (A_even F)]
  have h₂ := integrate' F r
  have hw := intervalIntegral.integral_nonneg_of_forall (μ:=volume) (a:=0) (b:=r)
    (by linarith only [hr]) (corr_pos F)
  unfold gap at h₂
  rw [intervalIntegral.integral_sub ((Ds_cont false F).intervalIntegrable _ _)
    ((As_cont false F).intervalIntegrable _ _)] at h₂
  have hs := mark_left.trans (monoPV (hr.trans (sw F r)))
  change _ ≤ _ + ∫ s in 0..r, A false F s
  linarith only [h₁,h₂,hw,hs]

theorem bottom_z (h : Good F) : Z false F 0 ≤ Q (x true F) := by
  by_contra! hv
  have he := kAt_anti h (h.pos true).1 hv.le
  rw [Arc.pressure h,Arc.pressure_at h] at he
  have ha := mul_nonneg dp.le (sq_nonneg (X false (x true F)))
  linarith only [mul_lt_mul_of_pos_left hv (C_pos false),he,
    conic false F 0,wall_conic false (x true F),ha]

theorem EndBand.lower (h : EndBand F) (v : ℚ) (hv : (6:ℝ)/100 ≤ v) (hv' : (v:ℝ) ≤ 1/10)
    (he : Q (x true F) ≤ B false v) :
    270000-(mark v:ℝ) ≤ total A false F := by
  have ha := w_le (by linarith only [hv]) ((bottom_z h.good).trans he)
  linarith only [monoPV ha,h.W,mark_fit v hv hv']

theorem upperQ {a : ℝ} (hl : 0 ≤ a) (hu : a ≤ x true F) : Q (x true F) ≤ 919679/10^6-a^2 := by
  have h := (Fractions.High.Z0F.range 910000 919679 (10^6) (by decide +kernel)).2
  push_cast at h
  rw [Fractions.Qpoly]
  linarith only [h,pow_le_pow_left₀ hl hu 2]

end
end Low77.Last
