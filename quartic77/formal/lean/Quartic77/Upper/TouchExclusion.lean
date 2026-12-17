import Quartic77.Upper.TouchBalance
import Quartic77.Upper.TouchDelta
import Quartic77.Upper.Full.Lower

/-! An arbitrary central orbit cannot enter the tangency band. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic75.Dynamics
open Quartic77.Upper (ChartLoop)
open Quartic77.Upper.Clear (dec dec_pos dec_le small energy)
open Quartic77.Upper.Tau (η)
theorem mean_pos : dec 331 < mean ref := by
  have hs := dec_le (by decide : 3900 ≤ 5000)
  have ht := dec_le (by decide : 39 ≤ 3900)
  have h : dec 330 < Scalar.nominal F ref := by
    simp only [ref,dec] at *
    simp only [one_div_pow] at *
    exact Upper.nominal_at hs ht
  rw [mean,lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt ?_ h
  have a : 10^1*dec 331 ≤ dec 330 := small (by decide)
  have b := mul_le_mul_of_nonneg_left Real.pi_le_four (dec_pos 331).le
  linarith only [a,b,dec_pos 331]

theorem avoid {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Quartic77.Concrete.system Γ)
    (hk : ∀ i, 0 < Chart.K (l.x i) (l.y i)) (u : ℝ) :
    3*η < |Quartic77.Upper.Clear.energy (l.x u) (l.y u)-Chart.T| := by
  by_contra! ht
  have hv (i : ℝ) : |level l i| ≤ dec 3999 := by
    refine (Quartic77.Upper.Tau.narrow l hp hk ht i).trans ?_
    have ha : 10^1*η ≤ dec 3999 := small (by decide)
    linarith only [ha,Quartic77.Upper.Tau.ηp]
  have hl := Quartic77.Upper.Tau.above l hp hk (t:=u) (by linarith only [(abs_le.mp ht).1])
  have hf : Free l := ⟨fun i => (l.safe hp i).posQ,hk,fun i => inBand (by decide : 7 < 3999) (hv i),hl⟩
  obtain ⟨i,s,hs,he⟩ := hf.balance ⟨rp,rb⟩ (fun s => rp.trans_le (refL s))
  have hi := comparison s (hf.regular i) hs (hv i)
  linarith only [he,hi,mean_pos,dec_le (by decide : 331 ≤ 400)]

end
end Full77.Touch
