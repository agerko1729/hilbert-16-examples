import Quartic77.Upper.Full.WideRate

/-! At a stationary point of a periodic gauge, the difference from the
nominal form must cancel its mean. -/
namespace Whole77
open Quartic77.Fixed Set Function Quartic75.Dynamics MeasureTheory
open Quartic77.Upper (ChartLoop)
noncomputable section
set_option autoImplicit false
local notation "Ω" => (2*Real.pi)
variable {h : ℝ}

theorem F_period (hh : h∈strip) : Periodic (fun s => F false s h) Ω := by
  intro t
  rw [show t+Ω = (t+Real.pi)+Real.pi by ring]
  simp only [F,D,denom,drive,move,extra,factor,gauge,x,step,Bool.false_eq_true,if_false,
    zero_mul,sub_zero,add_zero,mul_one,div_one,Rays.mu,Rays.ell,
    Half.dk _ hh,Half.corr _ hh,Half.dx _ hh,Half.dy _ hh,Half.ds _ hh,Half.n _ hh,Half.odd _ hh,
    Half.x,Half.y,Half.ev,Half.ab,Half.shift,neg_neg]

def mean (h : ℝ) := Full77.Scalar.nominal F h / Ω
def adjust (h s : ℝ) := s*mean h-∫ t in (0:ℝ)..s, F false t h

theorem adjust_has (hh : h∈strip) (s : ℝ) : HasDerivAt (adjust h) (mean h-F false s h) s := by
  have hc := F_cont hh
  have ht := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hasDerivAt_mul_const _).sub ht

theorem adjust_period (hh : h∈strip) : Periodic (adjust h) Ω := by
  let f := fun t => adjust h (t+Ω)-adjust h t
  have he (t : ℝ) : HasDerivAt f 0 t := by
    have h₁ := ((adjust_has hh (t+Ω)).comp_add_const t Ω).sub (adjust_has hh t)
    apply h₁.congr_deriv
    rw [show F false (t+Ω) h=F false t h from F_period hh t,sub_self]
  have h₀ : f 0=0 := by
    simp only [f,adjust,zero_add,zero_mul,intervalIntegral.integral_same,sub_zero,mean,
      Full77.Scalar.nominal]
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  intro t
  have ht := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt) (fun t => (he t).deriv) t 0
  exact sub_eq_zero.mp (ht.trans h₀)

variable {Γ : Set Plane} {l : ChartLoop Γ} {k : ℝ}

theorem Free.balance (h : Free l) (hk : k∈strip)
    (hs : ∀ t s, factor true s (level l t) ≠ 0 ∧ denom true s (level l t) ≠ 0) :
    ∃ t s, F true s (level l t) + mean k = F false s k := by
  obtain ⟨θ,hθ,hz,n,hn⟩ := h.angle
  let f := fun t => E (θ t) (level l t)+sigma*eps*adjust k (θ t)
  have he (t : ℝ) := h.along hθ hz t (hs t (θ t)).1 (hs t (θ t)).2
  have hd (t : ℝ) : HasDerivAt f
      ((sigma*eps*deriv θ t)*(F true (θ t) (level l t)+mean k-F false (θ t) k)) t := by
    apply ((he t).2.add (((adjust_has hk (θ t)).comp t (hθ t).hasDerivAt).const_mul
      (sigma*eps))).congr_deriv
    ring
  have hg : level l l.T=level l 0 := by
    have hl : l.z l.T=l.z 0 := by simpa only [zero_add] using l.repeatZ 0
    unfold level
    rw [hl]
  have hv : Periodic (fun s => E s (level l 0)) Ω := fun t => E_period t (h.regular 0)
  have h₀ : f 0=f l.T := by
    unfold f
    rw [hn,hg,(adjust_period hk).int_mul n (θ 0)]
    exact congrArg (fun u => u+sigma*eps*adjust k (θ 0)) (hv.int_mul n (θ 0)).symm
  have hc : ContinuousOn f (Icc 0 l.T) := fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨t,_,ht⟩ := exists_deriv_eq_zero l.pos hc h₀
  rw [(hd t).deriv] at ht
  have hv := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (mul_pos sigma_pos eps_pos).ne' (he t).1)
  exact ⟨t,θ t,sub_eq_zero.mp hv⟩

end
end Whole77
