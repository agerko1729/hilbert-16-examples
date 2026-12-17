import Quartic77.Upper.Full.Clearance

/-! A positive central level and a ray determine the physical point. -/
namespace Full77.Upper
open Set Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
local notation "Ω" => (2*Real.pi)

def height (x y : ℝ) := Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m-Chart.T

theorem unit_angle {u v : ℝ} (he : u^2+v^2=1) :
    ∃ θ∈Icc (0:ℝ) Ω, Real.cos θ=u ∧ Real.sin θ=v := by
  have hl : -1 ≤ u := by nlinarith only [he,sq_nonneg v]
  have hr : u ≤ 1 := by nlinarith only [he,sq_nonneg v]
  let t := Real.arccos u
  have hc : Real.cos t=u := Real.cos_arccos hl hr
  have hs : Real.sin t=|v| := by
    rw [show t=Real.arccos u from rfl,Real.sin_arccos, show 1-u^2=v^2 by linarith only [he],Real.sqrt_sq_eq_abs]
  have hp : 0 ≤ t := Real.arccos_nonneg _
  have hu : t ≤ Ω := (Real.arccos_le_pi _).trans (by linarith only [Real.pi_pos])
  rcases le_total 0 v with hv|hv
  · exact ⟨t,⟨hp,hu⟩,hc,hs.trans (abs_of_nonneg hv)⟩
  · refine ⟨Ω-t,⟨sub_nonneg.mpr hu,sub_le_self _ hp⟩,?_,?_⟩
    · rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,hc];ring
    · rw [Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi,hs,abs_of_nonpos hv];ring

def bx (θ : ℝ) := xi*Real.sin θ-d*Real.cos θ
def byRay (θ : ℝ) := -d*Real.sin θ-xi*Real.cos θ

theorem represent {x y : ℝ} (hr : 0 < x^2+y^2) :
    ∃ θ∈Icc (0:ℝ) Ω, ∃ r : ℝ, 0 < r ∧ x=r*bx θ ∧ y=r*byRay θ := by
  let z := Real.sqrt (J0*(x^2+y^2))
  have h₁ : 0 < z := Real.sqrt_pos.mpr (mul_pos J0_pos hr)
  have h₂ : z^2=J0*(x^2+y^2) := Real.sq_sqrt (mul_pos J0_pos hr).le
  have e : ((-d*x-xi*y)/z)^2+((xi*x-d*y)/z)^2=1 := by
    rw [div_pow,div_pow,←add_div,div_eq_one_iff_eq (pow_ne_zero _ h₁.ne'),h₂,norm_eq]
    ring
  obtain ⟨θ,hθ,hc,hs⟩ := unit_angle e
  refine ⟨θ,hθ,z/J0,div_pos h₁ J0_pos,?_,?_⟩
  · rw [bx,hc,hs]
    field_simp [J0_pos.ne',h₁.ne']
    rw [norm_eq];ring
  · rw [byRay,hc,hs]
    field_simp [J0_pos.ne',h₁.ne']
    rw [norm_eq];ring

theorem proj_U (θ r : ℝ) : Aux.U (r*bx θ) (r*byRay θ) = r*ang.B₁ θ := by
  change c*(r*bx θ)-e*(r*byRay θ)=r*(U0*Real.sin θ+W0*Real.cos θ)
  unfold bx byRay U0 W0 Aux.U Aux.W
  ring

theorem proj_W (θ r : ℝ) : Aux.W (r*bx θ) (r*byRay θ) = r*ang.B₂ θ := by
  change e*(r*bx θ)+c*(r*byRay θ)=r*(W0*Real.sin θ-U0*Real.cos θ)
  unfold bx byRay U0 W0 Aux.U Aux.W
  ring

theorem proj_Q (θ r : ℝ) : Chart.Q (r*bx θ) (r*byRay θ) = 1-ang.J θ*r^2 := by
  rw [Chart.Q,proj_U,proj_W]
  unfold Aux.Q Rays.J
  ring

theorem proj_K (θ r : ℝ) : Chart.K (r*bx θ) (r*byRay θ) = 1-ang.L θ*r^2 := by
  rw [Chart.K,proj_U,proj_W]
  unfold Aux.K Rays.L p q
  ring

theorem height_decreasing (θ : ℝ) {r s : ℝ} (hr : 0 ≤ r) (he : r < s)
    (hQ : 0 < Chart.Q (s*bx θ) (s*byRay θ)) (hK : 0 < Chart.K (s*bx θ) (s*byRay θ)) :
    height (s*bx θ) (s*byRay θ) < height (r*bx θ) (r*byRay θ) := by
  have hu : r^2 < s^2 := by nlinarith only [he,hr]
  have hq : Chart.Q (s*bx θ) (s*byRay θ) < Chart.Q (r*bx θ) (r*byRay θ) := by
    rw [proj_Q,proj_Q]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hu (ang_good.pos _)) _
  have hk : Chart.K (s*bx θ) (s*byRay θ) < Chart.K (r*bx θ) (r*byRay θ) := by
    rw [proj_K,proj_K]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hu (ang_good.L_pos _)) _
  exact sub_lt_sub_right (add_lt_add (Real.log_lt_log hQ hq)
    (div_lt_div_of_pos_right (Real.log_lt_log hK hk) Chart.m_pos)) _

theorem height_ray {θ h : ℝ} (hh : h∈band) :
    height (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ)=h := by
  have he : Real.log (ang.Q θ h)+Real.log (ang.K θ h)/Chart.m=Chart.T+h := ang_good.height θ hh
  rw [height,proj_Q,proj_K,←ang.Q_eq,←ang.K_eq,he];ring

theorem invert {x y h : ℝ} (hQ : 0 < Chart.Q x y) (hK : 0 < Chart.K x y)
    (he : height x y=h) (hh : h∈band) : ∃ θ∈Icc (0:ℝ) Ω, cart θ h = (x,y) := by
  have hz : 0 < x^2+y^2 := by
    by_contra! hz
    have hx : x=0 := by nlinarith only [hz,sq_nonneg x,sq_nonneg y]
    have hy : y=0 := by nlinarith only [hz,sq_nonneg x,sq_nonneg y]
    simp [hx,hy,height,Chart.Q,Chart.K,Aux.Q,Aux.K,Aux.U,Aux.W] at he
    linarith only [he,hh.2,T_bounds.2]
  obtain ⟨θ,hθ,r,hr,rfl,rfl⟩ := represent hz
  have hv := ang_good.lam_pos θ hh
  have hl : 0 < Chart.Q (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [proj_Q,←ang.Q_eq]; exact ang_good.Q_pos _ hh
  have hk : 0 < Chart.K (ang.lam θ h*bx θ) (ang.lam θ h*byRay θ) := by
    rw [proj_K,←ang.K_eq]; exact ang_good.K_pos _ hh
  have ha := height_ray (θ:=θ) hh
  have hu : ang.lam θ h=r := by
    rcases lt_trichotomy (ang.lam θ h) r with u|u|u
    · exact ((height_decreasing θ hv.le u hQ hK).ne (he.trans ha.symm)).elim
    · exact u
    · exact ((height_decreasing θ hr.le u hl hk).ne (ha.trans he.symm)).elim
  refine ⟨θ,hθ,?_⟩
  change (ang.x θ h,ang.y θ h)=_
  rw [ang_x,ang_y,hu]
  rfl

end
end Full77.Upper
