import Quartic77.Upper.TouchSpeed
import Quartic77.Upper.Full.Spin
import Quartic77.Upper.Lift

/-! Every central loop in the band above the cut admits angular coordinates. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic75.Dynamics
open Quartic77.Upper (ChartLoop Loop)
open Full77.Upper (height spin bx byRay)
theorem unique_ray {θ h r : ℝ} (hh : h∈band) (hr : 0 < r)
    (hQ : 0 < Chart.Q (r*bx θ) (r*byRay θ)) (hK : 0 < Chart.K (r*bx θ) (r*byRay θ))
    (he : height (r*bx θ) (r*byRay θ)=h) : ang.lam θ h=r := by
  have hv := ang_good.lam_pos θ hh
  have hl : 0 < Chart.Q (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [Full77.Upper.proj_Q]
    rw [←ang.Q_eq]; exact ang_good.Q_pos _ hh
  have hk : 0 < Chart.K (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [Full77.Upper.proj_K]
    rw [←ang.K_eq]; exact ang_good.K_pos _ hh
  have ha := Full77.Upper.height_ray (θ:=θ) hh
  rcases lt_trichotomy (ang.lam θ h) r with u|u|u
  · exact ((Full77.Upper.height_decreasing θ hv.le u hQ hK).ne (he.trans ha.symm)).elim
  · exact u
  · exact ((Full77.Upper.height_decreasing θ hr.le u hl hk).ne (ha.trans he.symm)).elim

variable {Γ : Set Plane} (l : ChartLoop Γ)

def level (t : ℝ) := height (l.z t).1 (l.z t).2

structure Free : Prop where
  Qpos : ∀ t, 0 < Chart.Q (l.z t).1 (l.z t).2
  Kpos : ∀ t, 0 < Chart.K (l.z t).1 (l.z t).2
  regular : ∀ t, level l t ∈ band
  Lpos : ∀ t, 0 < Aux.L (l.z t).2

variable {l}

theorem Free.radius (h : Free l) (t : ℝ) : 0 < (l.z t).1^2+(l.z t).2^2 := by
  by_contra! he
  have hu : (l.z t).1=0 := by nlinarith only [he,sq_nonneg (l.z t).1,sq_nonneg (l.z t).2]
  have hv : (l.z t).2=0 := by nlinarith only [he,sq_nonneg (l.z t).1,sq_nonneg (l.z t).2]
  have hw := (h.regular t).2
  simp [level,height,hu,hv,Chart.Q,Chart.K,Aux.Q,Aux.K,Aux.U,Aux.W] at hw
  linarith only [hw,T_bounds.2]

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
    have hs := unique_ray (h.regular t) hr hQ hK he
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


theorem evolution {t h a u : ℝ} (hh : h∈band) (hl : 0 < L t h)
    (he : Aux.alpha (x t h) (y t h) (d1 x t h*a+d2 x t h*u) (d1 y t h*a+d2 y t h*u)=0) :
    u=speed t h*a := by
  have e : Aux.alpha (x t h) (y t h) (d1 x t h*a+d2 x t h*u) (d1 y t h*a+d2 y t h*u)=
      Aux.alpha (x t h) (y t h) (d1 x t h) (d1 y t h)*a +
      Aux.alpha (x t h) (y t h) (d2 x t h) (d2 y t h)*u := by simp only [Aux.alpha_linear];ring
  rw [e,show d1 x t h = ang.dx false t h from ang_good.x_1 t hh,
    show d2 x t h = ang.dx true t h from ang_good.x_2 t hh,
    show d1 y t h = ang.dy false t h from ang_good.y_1 t hh,
    show d2 y t h = ang.dy true t h from ang_good.y_2 t hh,
    coeff false t hh,coeff true t hh] at he
  change ang.ab t h*(r t h*(0+eps*(ang.dy false t h/L t h))-H false t h)*a+
    ang.ab t h*(r t h*(1+eps*(ang.dy true t h/L t h))-H true t h)*u=0 at he
  have hb := (ang_good.ab_pos t hh).ne'
  field_simp at he
  have hu : ang.ab t h*(u*V t h-N t h*a)=0 := by
    unfold V N
    linear_combination he
  unfold speed
  rw [div_mul_eq_mul_div,eq_div_iff (vp t hh hl).ne']
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hb)

end
end Full77.Touch
