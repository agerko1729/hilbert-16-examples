import Quartic77.Upper.Axes
import Quartic75.DynamicsGeometry

/-! Each periodic orbit meets a connected interval of a transverse line
in at most one point. The parameter along the line may be nonlinear. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Function
noncomputable section
set_option autoImplicit false

variable {v : Plane → Plane} {Γ : Set Plane} {L : Line} {J : Set ℝ} {x y : ℝ}

theorem line_unique (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ) (hJ : J.OrdConnected)
    (hparam : ContinuousOn L.param J) (hinj : InjOn L.param J)
    (htrans : ∀ t∈J, wedge (v (L.mark t)) L.dir ≠ 0)
    (hx : x∈J) (hy : y∈J) (hpx : L.mark x ∈ Γ) (hpy : L.mark y ∈ Γ) : x = y := by
  obtain ⟨l,he,hz⟩ := loop_exists hv hΓ
  have hd := L.dir_ne (htrans x hx)
  let f := fun t => wedge (v (L.mark t)) L.dir
  have hm : ContinuousOn L.mark J := continuousOn_const.add (hparam.smul continuousOn_const)
  have hf : ContinuousOn f J := by
    have ht := hv.continuous.comp_continuousOn hm
    exact (ht.fst.mul continuousOn_const).sub (ht.snd.mul continuousOn_const)
  have hsig : ∀ t∈J, 0 < f x*f t := by
    intro t ht
    by_contra! h
    let g := fun s => f x*f s
    have hcg : ContinuousOn g J := continuousOn_const.mul hf
    have hspan : (g '' J).OrdConnected := (hJ.isPreconnected.image g hcg).ordConnected
    obtain ⟨z,hm,hze⟩ := hspan.out (mem_image_of_mem g ht) (mem_image_of_mem g hx)
      (show 0∈Icc (g t) (g x) from ⟨h,mul_self_nonneg _⟩)
    exact mul_ne_zero (htrans x hx) (htrans z hm) hze
  let a := L.dir.2
  let b := L.dir.1
  have hd' : a*a-(-b)*b ≠ 0 := by
    intro ha
    have he₁ : b=0 := by nlinarith only [ha,sq_nonneg a,sq_nonneg b]
    have he₂ : a=0 := by nlinarith only [ha,sq_nonneg a,sq_nonneg b]
    exact hd (Prod.ext he₁ he₂)
  let mat := Loop.mat a (-b) b a
  let m := l.linear a (-b) b a hd'
  let u := (mat L.origin).1
  let g := fun t => (mat (L.mark t)).2
  have hmark (t : ℝ) : mat (L.mark t) = (u,g t) := by
    refine Prod.ext ?_ rfl
    change a*(L.origin.1+L.param t*b)+(-b)*(L.origin.2+L.param t*a) = a*L.origin.1+(-b)*L.origin.2
    ring
  have hcont : ContinuousOn g J := (continuousOn_const.mul hm.fst).add (continuousOn_const.mul hm.snd)
  have hJ' := (hJ.isPreconnected.image g hcont).ordConnected
  have hP (t : ℝ) (ht : L.mark t ∈ Γ) : (u,g t) ∈ range m.z := by
    rw [←he] at ht
    obtain ⟨s,hs⟩ := ht
    exact ⟨s,(congrArg mat hs).trans (hmark t)⟩
  have hsg (t : ℝ) (ht : (m.z t).1 = u) (ht' : (m.z t).2 ∈ g '' J) :
      0 < f x*(m.V t).1 := by
    obtain ⟨z,hz',heq⟩ := ht'
    have hl : l.z t = L.mark z := by
      apply Loop.mat_inj hd'
      change m.z t = mat (L.mark z)
      rw [hmark]
      exact Prod.ext ht heq.symm
    have hd : (m.V t).1 = f z := by
      change a*(l.V t).1+(-b)*(l.V t).2=_
      rw [hz,comp_apply,hl]
      unfold f wedge a b
      ring
    rw [hd]
    exact hsig z hz'
  have hg := m.section_unique hJ' (mem_image_of_mem g hx) (mem_image_of_mem g hy)
    (hP x hpx) (hP y hpy) hsg
  have hxy : L.mark x = L.mark y := Loop.mat_inj hd' (by
    change mat (L.mark x) = mat (L.mark y)
    rw [hmark,hmark,hg])
  exact hinj hx hy (by rw [← L.coord_mark hd x,← L.coord_mark hd y,hxy])

end
end Quartic77.Upper
