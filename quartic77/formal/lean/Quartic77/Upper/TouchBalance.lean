import Quartic77.Upper.TouchRate
import Quartic77.Upper.TouchLoop
import Quartic77.Upper.Full.Period

/-! A periodic gauge requires a zero of the mean-corrected rate. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic75.Dynamics
open Quartic77.Upper (ChartLoop)
local notation "Ω" => (2*Real.pi)
variable {h : ℝ}

theorem F_period (hh : h∈Full77.Upper.intBand) : Periodic (fun s => F false s h) Ω := by
  intro t
  rw [show t+Ω = (t+Real.pi)+Real.pi by ring]
  simp only [F,D,denom,drive,move,extra,factor,gauge,x,step,Bool.false_eq_true,if_false,
    zero_mul,sub_zero,add_zero,mul_one,div_one,Rays.mu,Rays.ell,
    Half.dk _ hh.2,Half.corr _ hh.2,Half.dx _ hh.2,Half.dy _ hh.2,Half.ds _ hh.2,Half.n _ hh.2,Half.odd _ hh.2,
    Half.x,Half.y,Half.ev,Half.ab,Half.shift,neg_neg]

def mean (h : ℝ) := Full77.Scalar.nominal F h / Ω
def adjust (h s : ℝ) := s*mean h-∫ t in (0:ℝ)..s, F false t h

theorem adjust_has (hh : h∈Full77.Upper.intBand) (s : ℝ) : HasDerivAt (adjust h) (mean h-F false s h) s := by
  have hc := Full77.Upper.F_cont hh
  have ht := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hasDerivAt_mul_const _).sub ht

theorem adjust_period (hh : h∈Full77.Upper.intBand) : Periodic (adjust h) Ω := by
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


theorem per (hh : h ∈ band) : Periodic (fun s => G s h) Ω ∧ Periodic (fun s => Φ s h) Ω := by
  have ha (s : ℝ) : prim (ang.n false) (s+Real.pi) h = -prim (ang.n false) s h :=
    prim_half (fun t => Half.n t hh false) s
  constructor <;> intro s <;>
    rw [show s+Ω=(s+Real.pi)+Real.pi by ring] <;>
    simp only [G,Φ,b,Z,I,κ,w,L,x,y,gauge,ha,Half.odd _ hh,Half.ev,Half.shift,Half.x,Half.y,Half.ab,neg_neg]

variable {Γ : Set Plane} {l : ChartLoop Γ} {k : ℝ}

theorem Free.along (h : Free l) {θ : ℝ → ℝ} (ht : Differentiable ℝ θ)
    (hu : ∀ t, cart (θ t) (level l t)=l.z t) (t : ℝ) :
    0 < L (θ t) (level l t) ∧ deriv θ t ≠ 0 ∧ HasDerivAt (fun u => G (θ u) (level l u))
      (sigma*eps*rate (θ t) (level l t)*deriv θ t) t := by
  have hr := h.regular t
  have da := (ht t).hasDerivAt
  have db := (h.smooth t).hasDerivAt
  have hx := Full77.along (xd (θ t) hr) da db
  have hy := Full77.along (yd (θ t) hr) da db
  have hz := ((l.der t).congr_of_eventuallyEq (Filter.Eventually.of_forall hu)).unique (hx.prodMk hy)
  have ha := kill (l:=l) t
  have hl : 0 < L (θ t) (level l t) := by
    have hd := h.Lpos t
    rw [←hu t] at hd
    exact hd
  rw [hz,←hu t] at ha
  have he := evolution hr hl ha
  refine ⟨hl,?_,rate_der hr hl da (db.congr_deriv he)⟩
  intro hg
  apply l.nonzero t
  rw [hz,he,hg]
  simp

theorem Free.balance (h : Free l) (hk : k∈Full77.Upper.intBand) (hp : ∀ t, 0 < L t k) :
    ∃ t s, 0 < L s (level l t) ∧ rate s (level l t) + mean k = ideal s k := by
  obtain ⟨θ,hθ,hz,n,hn⟩ := h.angle
  let f := fun t => G (θ t) (level l t)+sigma*eps*(adjust k (θ t)-Φ (θ t) k)
  have he (t : ℝ) := h.along hθ hz t
  have hd (t : ℝ) : HasDerivAt f
      ((sigma*eps*deriv θ t)*(rate (θ t) (level l t)+mean k-ideal (θ t) k)) t := by
    have hv := (adjust_has hk (θ t)).sub (ideal_der (θ t) hk.2 (hp (θ t)))
    apply ((he t).2.2.add ((hv.comp t (hθ t).hasDerivAt).const_mul (sigma*eps))).congr_deriv
    ring
  have hg : level l l.T=level l 0 := by
    have hl : l.z l.T=l.z 0 := by simpa only [zero_add] using l.repeatZ 0
    unfold level
    rw [hl]
  have hu := ((per (h.regular 0)).1.int_mul n) (θ 0)
  have hv := ((per hk.2).2.int_mul n) (θ 0)
  change G _ _ = G _ _ at hu
  change Φ _ _ = Φ _ _ at hv
  have h₀ : f 0=f l.T := by
    unfold f
    rw [hn,hg,(adjust_period hk).int_mul n (θ 0),hu,hv]
  have hc : ContinuousOn f (Icc 0 l.T) := fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨t,_,ht⟩ := exists_deriv_eq_zero l.pos hc h₀
  rw [(hd t).deriv] at ht
  have ho := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (mul_pos sp ep).ne' (he t).2.1)
  exact ⟨t,θ t,(he t).1,sub_eq_zero.mp ho⟩

end
end Full77.Touch
