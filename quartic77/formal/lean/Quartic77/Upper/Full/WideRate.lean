import Quartic77.Upper.Full.WideMatch
import Quartic77.Upper.Full.Spin
import Quartic77.Upper.Lift

/-! The gauge derivative along a chart loop is the angular speed times
the corrected form. -/
namespace Whole77
open Quartic77.Fixed Set Function Quartic75.Dynamics
open Quartic77.Upper (ChartLoop Loop)
open Full77.Upper (height spin bx byRay)
noncomputable section
set_option autoImplicit false
variable {Γ : Set Plane} (l : ChartLoop Γ)

def level (t : ℝ) := height (l.z t).1 (l.z t).2

structure Free : Prop where
  Qpos : ∀ t, 0 < Chart.Q (l.z t).1 (l.z t).2
  Kpos : ∀ t, 0 < Chart.K (l.z t).1 (l.z t).2
  regular : ∀ t, level l t ∈ strip

variable {l}

theorem Free.radius (h : Free l) (t : ℝ) : 0 < (l.z t).1^2+(l.z t).2^2 := by
  by_contra! he
  have hu : (l.z t).1=0 := by nlinarith only [he,sq_nonneg (l.z t).1,sq_nonneg (l.z t).2]
  have hv : (l.z t).2=0 := by nlinarith only [he,sq_nonneg (l.z t).1,sq_nonneg (l.z t).2]
  have hw := (h.regular t).2
  simp [level,height,hu,hv,Chart.Q,Chart.K,Aux.Q,Aux.K,Aux.U,Aux.W] at hw

theorem Free.smooth (h : Free l) (t : ℝ) : DifferentiableAt ℝ (level l) t := by
  have u := (Quartic77.Upper.first_der (l.der t)).differentiableAt
  have v := (Quartic77.Upper.second_der (l.der t)).differentiableAt
  have hQ : DifferentiableAt ℝ (fun s => Chart.Q (l.z s).1 (l.z s).2) t := by
    unfold Chart.Q Aux.Q Aux.U Aux.W;fun_prop
  have hK : DifferentiableAt ℝ (fun s => Chart.K (l.z s).1 (l.z s).2) t := by
    unfold Chart.K Aux.K Aux.U Aux.W;fun_prop
  exact ((hQ.log (h.Qpos t).ne').add ((hK.log (h.Kpos t).ne').div_const _)).sub_const _

theorem Free.angle (h : Free l) :
    ∃ θ : ℝ → ℝ, Differentiable ℝ θ ∧ (∀ t, cart (θ t) (level l t)=l.z t) ∧
      ∃ n : ℤ, θ l.T = θ 0 + (n:ℝ)*(2*Real.pi) := by
  obtain ⟨θ,hd,hv⟩ := Full77.Upper.rotate_lift
    (fun t => Quartic77.Upper.first_der (l.der t)) (fun t => Quartic77.Upper.second_der (l.der t))
    l.cont.fst l.cont.snd h.radius
  refine ⟨θ,fun t => (hd t).differentiableAt,?_,?_⟩
  · intro t
    obtain ⟨r,hr,hx,hy⟩ := hv t
    have hQ : 0 < Chart.Q (r*bx (θ t)) (r*byRay (θ t)) := by rw [←hx,←hy];exact h.Qpos t
    have hK : 0 < Chart.K (r*bx (θ t)) (r*byRay (θ t)) := by rw [←hx,←hy];exact h.Kpos t
    have he : height (r*bx (θ t)) (r*byRay (θ t))=level l t := by rw [←hx,←hy];rfl
    have hs := unique_ray (strip_band (h.regular t)) hr hQ hK he
    apply Prod.ext
    · change ang.x _ _ = _
      rw [ang_x,hs,hx];rfl
    · change ang.y _ _ = _
      rw [ang_y,hs,hy];rfl
  · obtain ⟨r,hr,hx,hy⟩ := hv l.T
    obtain ⟨s,hs,hu,hv⟩ := hv 0
    have he : l.z l.T=l.z 0 := by simpa only [zero_add] using l.repeatZ 0
    exact Full77.Upper.lifted_period hr hs (by rw [←hx,←hu,he]) (by rw [←hy,←hv,he])

theorem kill (t : ℝ) :
    Aux.alpha (l.z t).1 (l.z t).2 (l.V t).1 (l.V t).2=0 := by
  rw [l.speed,Aux.alpha_linear]
  change (1/(Aux.L (l.z t).2)^2*(-Aux.alphaY _ _))*_ +
    (1/(Aux.L (l.z t).2)^2*Aux.alphaX _ _)*_ = 0
  ring

theorem evolution {s h a b : ℝ} (hh : h∈strip) (hf : factor true s h ≠ 0)
    (hd : denom true s h ≠ 0)
    (he : Aux.alpha (x s h) (y s h) (d1 x s h*a+d2 x s h*b) (d1 y s h*a+d2 y s h*b)=0) :
    b=eps*D true s h*a := by
  have e : Aux.alpha (x s h) (y s h) (d1 x s h*a+d2 x s h*b) (d1 y s h*a+d2 y s h*b)=
      Aux.alpha (x s h) (y s h) (d1 x s h) (d1 y s h)*a +
      Aux.alpha (x s h) (y s h) (d2 x s h) (d2 y s h)*b := by simp only [Aux.alpha_linear]; ring
  rw [e,show d1 x s h = ang.dx false s h from ang_good.x_1 s (strip_band hh),
    show d2 x s h = ang.dx true s h from ang_good.x_2 s (strip_band hh),
    show d1 y s h = ang.dy false s h from ang_good.y_1 s (strip_band hh),
    show d2 y s h = ang.dy true s h from ang_good.y_2 s (strip_band hh),
    alpha_coeff false s hh hf,alpha_coeff true s hh hf] at he
  change ang.ab s h*factor true s h*(0-eps*drive false true s h)*a+
    ang.ab s h*factor true s h*denom true s h*b=0 at he
  have eh : (ang.ab s h*factor true s h)*(denom true s h*b-eps*drive false true s h*a)=0 := by
    linear_combination he
  have hc := (mul_eq_zero.mp eh).resolve_left (mul_ne_zero (ang_good.ab_pos s (strip_band hh)).ne' hf)
  unfold D
  field_simp
  linarith only [hc]

theorem E_rate {s h a b : ℝ} (hh : h∈strip) (hf : factor true s h ≠ 0)
    (hd : denom true s h ≠ 0) (he : b=eps*D true s h*a) :
    d1 E s h*a+d2 E s h*b=sigma*eps*F true s h*a := by
  have hc : D true s h*denom true s h=drive false true s h := div_mul_cancel₀ _ hd
  change part false E s h*a+part true E s h*b=_
  rw [E_part s hh hf false,E_part s hh hf true,he,show sigma=eps*gamma from rfl]
  simp only [F,denom,drive,step,tag,Bool.false_eq_true,if_false,if_true] at hc ⊢
  linear_combination eps*a*hc

theorem Free.along (h : Free l) {θ : ℝ → ℝ} (ht : Differentiable ℝ θ)
    (hu : ∀ t, cart (θ t) (level l t)=l.z t) (t : ℝ)
    (hf : factor true (θ t) (level l t) ≠ 0) (hd : denom true (θ t) (level l t) ≠ 0) :
    deriv θ t ≠ 0 ∧ HasDerivAt (fun u => E (θ u) (level l u))
      (sigma*eps*F true (θ t) (level l t)*deriv θ t) t := by
  have hr := h.regular t
  have hb := strip_band hr
  have da := (ht t).hasDerivAt
  have db := (h.smooth t).hasDerivAt
  have hx := Whole77.along ((ang_good.x_smooth (θ t) hb).differentiableAt (by norm_num)) da db
  have hy := Whole77.along ((ang_good.y_smooth (θ t) hb).differentiableAt (by norm_num)) da db
  have hp := hx.prodMk hy
  have hz := ((l.der t).congr_of_eventuallyEq (Filter.Eventually.of_forall hu)).unique hp
  have ha := kill (l:=l) t
  rw [hz,←hu t] at ha
  have hd' := evolution hr hf hd ha
  have he := Whole77.along (E_one (θ t) hr hf).differentiableAt_one da db
  refine ⟨?_,he.congr_deriv (E_rate hr hf hd hd')⟩
  intro ha
  apply l.nonzero t
  rw [hz,hd',ha]
  simp

end
end Whole77
