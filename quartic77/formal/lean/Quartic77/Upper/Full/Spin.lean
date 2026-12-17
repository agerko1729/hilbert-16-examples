import Quartic77.Upper.Full.Invert

/-! A real angular lift of a C¹ curve disjoint from the center. -/
namespace Full77.Upper
open Set MeasureTheory
noncomputable section
set_option autoImplicit false

def spin (x y X Y : ℝ) := (x*Y-y*X)/(x^2+y^2)
def swell (x y X Y : ℝ) := (x*X+y*Y)/(x^2+y^2)

private theorem directions {x y X Y : ℝ} (h : 0 < x^2+y^2) :
    X = swell x y X Y*x-spin x y X Y*y ∧ Y = swell x y X Y*y+spin x y X Y*x := by
  unfold swell spin
  constructor <;> field_simp <;> ring

variable {x y X Y : ℝ → ℝ}

theorem rotate_lift (dx : ∀ t, HasDerivAt x (X t) t) (dy : ∀ t, HasDerivAt y (Y t) t)
    (cx : Continuous X) (cy : Continuous Y) (hp : ∀ t, 0 < (x t)^2+(y t)^2) :
    ∃ a : ℝ→ℝ, (∀ t, HasDerivAt a (spin (x t) (y t) (X t) (Y t)) t) ∧
      ∀ t, ∃ r : ℝ, 0 < r ∧ x t=r*bx (a t) ∧ y t=r*byRay (a t) := by
  obtain ⟨θ,_,r,hr,hx,hy⟩ := represent (hp 0)
  let ω := fun t => spin (x t) (y t) (X t) (Y t)
  let ν := fun t => swell (x t) (y t) (X t) (Y t)
  have hcx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (dy t).continuousAt)
  have hw : Continuous ω := ((hcx.mul cy).sub (hcy.mul cx)).div ((hcx.pow 2).add (hcy.pow 2))
    (fun t => (hp t).ne')
  have hv : Continuous ν := ((hcx.mul cx).add (hcy.mul cy)).div ((hcx.pow 2).add (hcy.pow 2))
    (fun t => (hp t).ne')
  let a := fun t => θ + ∫ s in 0..t, ω s
  let b := fun t => Real.exp (-(∫ s in 0..t, ν s))
  have dbp (t : ℝ) : 0 < b t := Real.exp_pos _
  have da (t : ℝ) : HasDerivAt a (ω t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add _
  have db (t : ℝ) : HasDerivAt b (b t*(-ν t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).neg.exp
  let f := fun t => b t*(x t*Real.sin (a t)-y t*Real.cos (a t))
  let g := fun t => b t*(x t*Real.cos (a t)+y t*Real.sin (a t))
  have dxy (t : ℝ) : X t=ν t*x t-ω t*y t ∧ Y t=ν t*y t+ω t*x t := directions (hp t)
  have df (t : ℝ) : HasDerivAt f 0 t := by
    apply ((db t).mul (((dx t).mul (da t).sin).sub ((dy t).mul (da t).cos))).congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [(dxy t).1,(dxy t).2]
    ring
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    apply ((db t).mul (((dx t).mul (da t).cos).add ((dy t).mul (da t).sin))).congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply]
    rw [(dxy t).1,(dxy t).2]
    ring
  have hf : f 0=r*xi := by
    simp only [f,b,a,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul,add_zero,hx,hy,bx,byRay]
    linear_combination r*xi*Real.sin_sq_add_cos_sq θ
  have hg : g 0=-r*d := by
    simp only [g,b,a,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul,add_zero,hx,hy,bx,byRay]
    linear_combination -r*d*Real.sin_sq_add_cos_sq θ
  refine ⟨a,da,fun t => ⟨r/b t,div_pos hr (dbp _),?_,?_⟩⟩
  all_goals
    have hu := (is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt) (fun t => (df t).deriv) t 0).trans hf
    have hv := (is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt) (fun t => (dg t).deriv) t 0).trans hg
    unfold f at hu
    unfold g at hv
    rw [div_mul_eq_mul_div,eq_div_iff (dbp t).ne']
  · unfold bx
    linear_combination Real.sin (a t)*hu+Real.cos (a t)*hv-b t*x t*Real.sin_sq_add_cos_sq (a t)
  · unfold byRay
    linear_combination -Real.cos (a t)*hu+Real.sin (a t)*hv-b t*y t*Real.sin_sq_add_cos_sq (a t)

theorem lifted_period {a b r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : r*bx a = s*bx b) (hy : r*byRay a = s*byRay b) :
    ∃ n : ℤ, a = b + (n:ℝ)*(2*Real.pi) := by
  have he (t : ℝ) : (bx t)^2+(byRay t)^2=J0 := by
    rw [bx,byRay,norm_eq]
    linear_combination (xi^2+d^2)*Real.sin_sq_add_cos_sq t
  have hm : r^2*J0=s^2*J0 := by
    nth_rw 1 [←he a]
    rw [←he b,mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,←mul_pow,hx,hy]
  have h : r=s := by nlinarith only [mul_right_cancel₀ J0_pos.ne' hm,hr,hs]
  subst s
  have h₁ := mul_left_cancel₀ hr.ne' hx
  have h₂ := mul_left_cancel₀ hr.ne' hy
  unfold bx at h₁
  unfold byRay at h₂
  have hc : Real.cos a = Real.cos b := by
    apply mul_left_cancel₀ J0_pos.ne'
    rw [norm_eq]
    linear_combination -d*h₁-xi*h₂
  have hd : Real.sin a = Real.sin b := by
    apply mul_left_cancel₀ J0_pos.ne'
    rw [norm_eq]
    linear_combination xi*h₁-d*h₂
  have h₃ : Real.cos (a-b)=1 := by
    rw [Real.cos_sub,hc,hd]
    linarith only [Real.sin_sq_add_cos_sq b]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp h₃
  exact ⟨n,by linarith only [hn]⟩

end
end Full77.Upper
