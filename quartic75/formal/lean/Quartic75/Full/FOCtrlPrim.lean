import Quartic75.Full.FOPrim
import Quartic75.Full.FOCtrl

/-! # The half-turn primitive preserves uniform estimates in the height -/
namespace Full75
open Real MeasureTheory
noncomputable section
set_option autoImplicit false
variable {f : ℝ → ℝ → ℝ} {h k C : ℝ}

private theorem half_bound {g : ℝ → ℝ} (t : ℝ) (hc : ∀ s, |g s| ≤ C) :
    |-(∫ s in t..t+Real.pi, g s)/2| ≤ 2*C := by
  have h₀ := (abs_nonneg _).trans (hc t)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=t+Real.pi)
    (f:=g) (fun s _ => hc s)
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos pi_pos] at hb
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb,mul_le_mul_of_nonneg_left pi_le_four h₀]

private theorem half_close (t : ℝ) (hh : Continuous (fun s => f s h))
    (hk : Continuous (fun s => f s k)) (he : ∀ s, |f s h-f s k| ≤ C) :
    |prim f t h-prim f t k| ≤ 2*C := by
  have hv := half_bound t (g:=fun s => f s h-f s k) he
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _)] at hv
  unfold prim
  rw [← sub_div,neg_sub_neg,← neg_sub]
  exact hv

private theorem d_cont (hf : COne f) (hh : h ∈ strip) : Continuous (fun t => d2 f t h) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd : ContinuousAt (fun s => (s,h)) t := continuousAt_id.prodMk continuousAt_const
  exact (hf.vert t hh).comp (f:=fun s => (s,h)) hd

theorem Ctrl.prim (hs : Ctrl (fun _ => f) C) : Ctrl (fun _ => Full75.prim f) (2*C) := by
  have hf : COne f := fun t h hh => hs.smooth true t h hh
  refine ⟨fun _ t h hh => prim_smooth hf t hh,?_,?_,?_,?_⟩
  · intro b t h hh
    exact half_bound t (fun s => hs.size b s h hh)
  · intro b t h hh
    rw [prim_d2 hf t hh]
    exact half_bound t (fun s => hs.slope b s h hh)
  · intro t h k hh hk he
    rw [mul_assoc]
    exact half_close t (hf.cont hh) (hf.cont hk) (fun s => hs.close s h k hh hk he)
  · intro t h k hh hk he
    rw [prim_d2 hf t hh,prim_d2 hf t hk,mul_assoc]
    exact half_close t (d_cont hf hh) (d_cont hf hk) (fun s => hs.closeSlope s h k hh hk he)
end
end Full75
