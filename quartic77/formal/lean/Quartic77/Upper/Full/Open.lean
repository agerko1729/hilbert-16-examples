import Quartic77.Upper.Full.Invert
import Quartic77.Full.FODeriv

/-! Full central parametrization through arbitrarily small radii.
The center is the open domain's upper endpoint. -/
namespace Whole77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false

export Full77 (p q c e d a a_pos p_bounds q_bounds d_bounds c_bounds e_bounds d_sharp gamma U0 W0
  J0 energy phase rot norm_eq J0_bounds J0_pos T_bounds)
export Cap77 (xi eps sigma eps_pos sigma_pos sigma_le eps_power)
export Cap75 (d1 d2 d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth along)
export Center77 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small sgn)

def band : Set ℝ := Ioo (-(1/10^7)) (-Chart.T)
def strip : Set ℝ := Ioo 0 (-Chart.T)
def radii : Set ℝ := Ioo 0 (84/1000)
def z (C h : ℝ) := Classical.epsilon (fun r => r ∈ radii ∧ energy C r = Chart.T+h)

structure Rays where
  B₁ : ℝ → ℝ
  B₂ : ℝ → ℝ

def ang : Rays := ⟨fun t => U0*Real.sin t+W0*Real.cos t,fun t => W0*Real.sin t-U0*Real.cos t⟩
def rat : Rays := ⟨fun t => U0*(1-t^2)-2*W0*t,fun t => W0*(1-t^2)+2*U0*t⟩

namespace Rays
variable (r : Rays)
def J (t : ℝ) := (r.B₁ t)^2+(r.B₂ t)^2
def L (t : ℝ) := p*(r.B₁ t)^2+q*(r.B₂ t)^2
def C (t : ℝ) := r.L t/r.J t
def lam (t h : ℝ) := Real.sqrt (z (r.C t) h / r.J t)
def U (t h : ℝ) := r.lam t h*r.B₁ t
def W (t h : ℝ) := r.lam t h*r.B₂ t
def x (t h : ℝ) := c*r.U t h+e*r.W t h
def y (t h : ℝ) := -e*r.U t h+c*r.W t h
def cart (t h : ℝ) := (r.x t h,r.y t h)
def Q (t h : ℝ) := Aux.Q (r.U t h) (r.W t h)
def K (t h : ℝ) := Aux.K (r.U t h) (r.W t h)
def den (t h : ℝ) := Chart.m*r.J t*r.K t h+r.L t*r.Q t h
structure Regular : Prop where
  first : ContDiff ℝ 4 r.B₁
  second : ContDiff ℝ 4 r.B₂
  pos : ∀ t, 0 < r.J t

end Rays

abbrev U := ang.U
abbrev W := ang.W
abbrev x := ang.x
abbrev y := ang.y
abbrev cart := ang.cart
abbrev Q := ang.Q
abbrev K := ang.K

theorem strip_band : strip ⊆ band := by
  intro h hh
  constructor <;> linarith only [hh.1,hh.2]

end
end Whole77


/-! # Direction and rotation identities of the two parametrizations -/
namespace Whole77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {r : Rays}

theorem ang_J (t : ℝ) : ang.J t = J0 := by
  unfold Rays.J ang J0
  linear_combination (U0^2+W0^2)*Real.sin_sq_add_cos_sq t

theorem rat_J (t : ℝ) : rat.J t = J0*(1+t^2)^2 := by
  unfold Rays.J rat J0
  ring

theorem ang_good : ang.Regular where
  first := by unfold ang; fun_prop
  second := by unfold ang; fun_prop
  pos t := by rw [ang_J]; exact J0_pos

theorem rat_good : rat.Regular where
  first := by unfold rat; fun_prop
  second := by unfold rat; fun_prop
  pos t := by rw [rat_J]; exact mul_pos J0_pos (by positivity)

theorem ang_x (t h : ℝ) : ang.x t h = ang.lam t h*(xi*Real.sin t-d*Real.cos t) := by
  change c*(ang.lam t h*(U0*Real.sin t+W0*Real.cos t)) +
    e*(ang.lam t h*(W0*Real.sin t-U0*Real.cos t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination ang.lam t h*(xi*Real.sin t-d*Real.cos t)*rot

theorem ang_y (t h : ℝ) : ang.y t h = ang.lam t h*(-d*Real.sin t-xi*Real.cos t) := by
  change -e*(ang.lam t h*(U0*Real.sin t+W0*Real.cos t)) +
    c*(ang.lam t h*(W0*Real.sin t-U0*Real.cos t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination ang.lam t h*(-d*Real.sin t-xi*Real.cos t)*rot

theorem ang_B₁ (t : ℝ) : HasDerivAt ang.B₁ (-ang.B₂ t) t := by
  apply (((Real.hasDerivAt_sin t).const_mul U0).add ((Real.hasDerivAt_cos t).const_mul W0)).congr_deriv
  unfold ang; ring
theorem ang_B₂ (t : ℝ) : HasDerivAt ang.B₂ (ang.B₁ t) t := by
  apply (((Real.hasDerivAt_sin t).const_mul W0).sub ((Real.hasDerivAt_cos t).const_mul U0)).congr_deriv
  unfold ang; ring

theorem rat_B₁ (t : ℝ) : HasDerivAt rat.B₁ (-2*U0*t-2*W0) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul U0).sub
    ((hasDerivAt_id' t).const_mul (2*W0))).congr_deriv
  norm_num
  ring
theorem rat_B₂ (t : ℝ) : HasDerivAt rat.B₂ (-2*W0*t+2*U0) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul W0).add
    ((hasDerivAt_id' t).const_mul (2*U0))).congr_deriv
  norm_num
  ring

theorem Rays.Uid (r : Rays) (t h : ℝ) : Aux.U (r.x t h) (r.y t h) = r.U t h := by
  unfold Aux.U Rays.x Rays.y
  linear_combination r.U t h*rot

theorem Rays.Wid (r : Rays) (t h : ℝ) : Aux.W (r.x t h) (r.y t h) = r.W t h := by
  unfold Aux.W Rays.x Rays.y
  linear_combination r.W t h*rot

namespace Rays.Regular
variable (H : r.Regular)
include H

theorem J_smooth : ContDiff ℝ 4 r.J := (H.first.pow 2).add (H.second.pow 2)
theorem L_smooth : ContDiff ℝ 4 r.L :=
  (contDiff_const.mul (H.first.pow 2)).add (contDiff_const.mul (H.second.pow 2))
theorem C_smooth : ContDiff ℝ 4 r.C := H.L_smooth.div H.J_smooth (fun t => (H.pos t).ne')

theorem C_bounds (t : ℝ) : r.C t ∈ Ioo 1 11 := by
  have hpq : p ≤ q := by linarith only [p_bounds.2,q_bounds.1]
  have hl : p*r.J t ≤ r.L t := by
    unfold J L
    linarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg (r.B₂ t))]
  have hu : r.L t ≤ q*r.J t := by
    unfold J L
    linarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg (r.B₁ t))]
  have he : p ≤ r.C t := (le_div_iff₀ (H.pos t)).mpr hl
  have hf : r.C t ≤ q := (div_le_iff₀ (H.pos t)).mpr hu
  constructor <;> linarith only [he,hf,p_bounds.1,q_bounds.2]

theorem L_pos (t : ℝ) : 0 < r.L t := by
  have h : 1 < r.L t/r.J t := (H.C_bounds t).1
  rw [lt_div_iff₀ (H.pos t)] at h
  linarith only [h,H.pos t]

end Rays.Regular
end
end Whole77

namespace Whole77
open Quartic77.Fixed Set
noncomputable section
variable {C h : ℝ}
namespace Radius


theorem conics (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc 0 (84/1000)) :
    91/100 < 1-r ∧ 1-r ≤ 1 ∧ 7/100 < 1-C*r ∧ 1-C*r ≤ 1 := by
  have hl := mul_le_mul hc.2.le hr.2 (show 0 ≤ r by linarith only [hr.1]) (by norm_num)
  have hu := mul_nonneg (show 0 ≤ C by linarith only [hc.1]) (show 0 ≤ r by linarith only [hr.1])
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hr.1,hr.2]

private theorem upper (hc : C ∈ Ioo 1 11) : energy C (84/1000) ≤ -87/1000 := by
  have ha := (show Low77.LogOK 916 916 1000 (-88) (-87) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at ha
  have ht : Real.log (1-C*(84/1000))/Chart.m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith only [hc.2]) (by linarith only [hc.1]))
      Chart.m_pos.le
  rw [energy,show (1:ℝ)-84/1000 = 916/1000 by ring]
  linarith only [ha.2,ht]

theorem deriv (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc 0 (84/1000)) :
    HasDerivAt (energy C) (-1/(1-r)-C/(1-C*r)/Chart.m) r := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have h := hasDerivAt_id' r
  apply (((h.const_sub 1).log hz.ne').add ((((h.const_mul C).const_sub 1).log hk.ne').div_const Chart.m)).congr_deriv
  ring

theorem negative (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc 0 (84/1000)) :
    -1/(1-r)-C/(1-C*r)/Chart.m < 0 := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have hp : 0 < C := zero_lt_one.trans hc.1
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (by norm_num) hz).trans (div_pos (div_pos hp hk) Chart.m_pos))

theorem anti (hc : C ∈ Ioo 1 11) : StrictAntiOn (energy C) (Icc 0 (84/1000)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (deriv hc hs).continuousAt.continuousWithinAt)
  intro t ht
  rw [(deriv hc (interior_subset ht)).deriv]
  exact negative hc (interior_subset ht)

theorem spec (hc : C ∈ Ioo 1 11) (hh : h ∈ band) :
    z C h ∈ radii ∧ energy C (z C h) = Chart.T+h := by
  apply Classical.epsilon_spec (p:=fun r => r ∈ radii ∧ energy C r = Chart.T+h)
  have hu : Chart.T+h < energy C 0 := by simp [energy];linarith only [hh.2]
  have hl : energy C (84/1000) < Chart.T+h := by linarith only [T_bounds.1,hh.1,upper hc]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 84/1000 by norm_num)
    (fun _ ht => (deriv hc ht).continuousAt.continuousWithinAt) ⟨hl.le,hu.le⟩
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by intro h;rw [h,he] at hu;exact hu.false),
    lt_of_le_of_ne hx.2 (by intro h;rw [← h,he] at hl;exact hl.false)⟩,he⟩

theorem unique (hc : C ∈ Ioo 1 11) (hh : h ∈ band) {x : ℝ}
    (hx : x ∈ radii) (he : energy C x = Chart.T+h) : z C h = x :=
  (anti hc).injOn (Ioo_subset_Icc_self (spec hc hh).1) (Ioo_subset_Icc_self hx) ((spec hc hh).2.trans he.symm)

end Radius
end
end Whole77

/-! # Joint smoothness of the squared radius -/
namespace Whole77.Radius
open Quartic77.Fixed Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {C h : ℝ}

theorem smooth (hc : C ∈ Ioo 1 11) (hh : h ∈ band) :
    ContDiffAt ℝ 4 (uncurry z) (C,h) := by
  let r := z C h
  let p := (C,h)
  let f := fun x : (ℝ × ℝ) × ℝ => energy x.1.1 x.2 - (Chart.T+x.1.2)
  have hr := spec hc hh
  have hk := conics hc (Ioo_subset_Icc_self hr.1)
  have hq : 0 < 1-r := lt_trans (by norm_num) hk.1
  have hy : 0 < 1-C*r := lt_trans (by norm_num) hk.2.2.1
  have hf : ContDiffAt ℝ 4 f (p,r) :=
    (((contDiffAt_const.sub contDiffAt_snd).log hq.ne').add
      (((contDiffAt_const.sub (contDiffAt_fst.fst.mul contDiffAt_snd)).log hy.ne').div_const Chart.m)).sub
      (contDiffAt_const.add contDiffAt_fst.snd)
  have pn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p r)
    have hd := ((deriv hc (Ioo_subset_Icc_self hr.1)).sub_const (Chart.T+h)).hasFDerivAt_equiv
      (negative hc (Ioo_subset_Icc_self hr.1)).ne
    exact ⟨_,hd.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 4 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = r := hf.implicitFunction_apply_self pn hinv
  have hu : radii ∈ 𝓝 (g p) := by rw [eg]; exact isOpen_Ioo.mem_nhds hr.1
  apply hg.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually hu,
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hc),
    continuousAt_snd.eventually (show band ∈ 𝓝 h from isOpen_Ioo.mem_nhds hh),
    hf.eventually_apply_implicitFunction pn hinv] with t ht ha hb he
  apply unique ha hb ht
  change energy t.1 (g t) - (Chart.T+t.2) = energy C (z C h) - (Chart.T+h) at he
  rw [hr.2,sub_self,sub_eq_zero] at he
  exact he


end
end Whole77.Radius

/-! # Cartesian coordinates and height of the full ovals -/
namespace Whole77.Rays
open Quartic77.Fixed Set Function
noncomputable section
set_option autoImplicit false

theorem Q_eq (r : Rays) (t h : ℝ) : r.Q t h = 1-r.J t*(r.lam t h)^2 := by
  unfold Q U W J Aux.Q
  ring

theorem K_eq (r : Rays) (t h : ℝ) : r.K t h = 1-r.L t*(r.lam t h)^2 := by
  unfold K U W L p q Aux.K
  ring

namespace Regular
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem z_pos : 0 < z (r.C t) h := (Radius.spec (G.C_bounds t) hh).1.1

theorem lam_pos : 0 < r.lam t h := Real.sqrt_pos.mpr (div_pos (G.z_pos t hh) (G.pos t))

theorem lam_sq : (r.lam t h)^2 = z (r.C t) h / r.J t :=
  Real.sq_sqrt (div_nonneg (G.z_pos t hh).le (G.pos t).le)

theorem Q_id : r.Q t h = 1-z (r.C t) h := by
  rw [Q_eq,G.lam_sq t hh,mul_div_cancel₀ _ (G.pos t).ne']

theorem K_id : r.K t h = 1-r.C t*z (r.C t) h := by
  rw [K_eq,G.lam_sq t hh,C]
  ring

theorem QK_bounds : 91/100 < r.Q t h ∧ r.Q t h ≤ 1 ∧ 7/100 < r.K t h ∧ r.K t h ≤ 1 := by
  rw [G.Q_id t hh,G.K_id t hh]
  exact Radius.conics (G.C_bounds t) (Ioo_subset_Icc_self (Radius.spec (G.C_bounds t) hh).1)

theorem Q_pos : 0 < r.Q t h := lt_trans (by norm_num) (G.QK_bounds t hh).1
theorem K_pos : 0 < r.K t h := lt_trans (by norm_num) (G.QK_bounds t hh).2.2.1

theorem den_pos : 0 < r.den t h := add_pos (mul_pos (mul_pos Chart.m_pos (G.pos t)) (G.K_pos t hh))
  (mul_pos (G.L_pos t) (G.Q_pos t hh))

theorem height : Quartic77.Fixed.Dyadic.ChordForm.height (r.U t h) (r.W t h) = Chart.T+h := by
  change Real.log (r.Q t h)+Real.log (r.K t h)/Chart.m = _
  rw [G.Q_id t hh,G.K_id t hh]
  exact (Radius.spec (G.C_bounds t) hh).2

theorem lam_smooth : ContDiffAt ℝ 4 (uncurry r.lam) (t,h) := by
  have hz : ContDiffAt ℝ 4 (fun p : ℝ × ℝ => z (r.C p.1) p.2) (t,h) :=
    (Radius.smooth (G.C_bounds t) hh).comp (f:=fun p : ℝ×ℝ => (r.C p.1,p.2)) (t,h)
      ((G.C_smooth.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  exact (hz.div (G.J_smooth.comp contDiff_fst).contDiffAt (G.pos t).ne').sqrt
    (div_pos (G.z_pos t hh) (G.pos t)).ne'

theorem U_smooth : ContDiffAt ℝ 4 (uncurry r.U) (t,h) :=
  (G.lam_smooth t hh).mul (G.first.comp contDiff_fst).contDiffAt
theorem W_smooth : ContDiffAt ℝ 4 (uncurry r.W) (t,h) :=
  (G.lam_smooth t hh).mul (G.second.comp contDiff_fst).contDiffAt
theorem x_smooth : ContDiffAt ℝ 4 (uncurry r.x) (t,h) :=
  (contDiffAt_const.mul (G.U_smooth t hh)).add (contDiffAt_const.mul (G.W_smooth t hh))
theorem y_smooth : ContDiffAt ℝ 4 (uncurry r.y) (t,h) :=
  (contDiffAt_const.mul (G.U_smooth t hh)).add (contDiffAt_const.mul (G.W_smooth t hh))
theorem cart_smooth : ContDiffAt ℝ 4 (uncurry r.cart) (t,h) := (G.x_smooth t hh).prodMk (G.y_smooth t hh)
theorem Q_smooth : ContDiffAt ℝ 4 (uncurry r.Q) (t,h) :=
  (contDiffAt_const.sub ((G.U_smooth t hh).pow 2)).sub ((G.W_smooth t hh).pow 2)
theorem K_smooth : ContDiffAt ℝ 4 (uncurry r.K) (t,h) :=
  (contDiffAt_const.sub (contDiffAt_const.mul ((G.U_smooth t hh).pow 2))).sub
    (contDiffAt_const.mul ((G.W_smooth t hh).pow 2))
end Regular
end
end Whole77.Rays

/-! # Two partial derivatives of the radius and the resulting planar directions -/
namespace Whole77.Rays.Regular
open Quartic77.Fixed Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem lam_1 : d1 r.lam t h =
    -r.lam t h*(deriv r.J t*Chart.m*r.K t h+deriv r.L t*r.Q t h)/(2*r.den t h) := by
  have hv := d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))
  have hj := (G.J_smooth.differentiable (by norm_num) t).hasDerivAt
  have hl := (G.L_smooth.differentiable (by norm_num) t).hasDerivAt
  have hp := (G.Q_pos t hh).ne'
  have hk := (G.K_pos t hh).ne'
  have hq := ((hj.mul (hv.pow 2)).const_sub 1).log (show 1-r.J t*r.lam t h^2 ≠ 0 by rwa [← Q_eq])
  have hr := ((hl.mul (hv.pow 2)).const_sub 1).log (show 1-r.L t*r.lam t h^2 ≠ 0 by rwa [← K_eq])
  have he : (fun s => Real.log (1-r.J s*r.lam s h^2) + Real.log (1-r.L s*r.lam s h^2)/Chart.m)
      =ᶠ[𝓝 t] (fun _ => Chart.T+h) := Filter.Eventually.of_forall (fun s => by
        dsimp only
        rw [← Q_eq,← K_eq]
        exact G.height s hh)
  have hd := (hq.add (hr.div_const Chart.m)).unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,← Q_eq,← K_eq] at hd
  field_simp [hp,hk,Chart.m_pos.ne'] at hd
  apply (eq_div_iff (mul_ne_zero (by norm_num) (G.den_pos t hh).ne')).mpr
  apply mul_left_cancel₀ (G.lam_pos t hh).ne'
  unfold den
  linear_combination -hd

theorem lam_2 : d2 r.lam t h = -Chart.m*r.Q t h*r.K t h/(2*r.lam t h*r.den t h) := by
  have hv := d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))
  have hp := (G.Q_pos t hh).ne'
  have hk := (G.K_pos t hh).ne'
  have hq := (((hv.pow 2).const_mul (r.J t)).const_sub 1).log (show 1-r.J t*r.lam t h^2 ≠ 0 by rwa [← Q_eq])
  have hr := (((hv.pow 2).const_mul (r.L t)).const_sub 1).log (show 1-r.L t*r.lam t h^2 ≠ 0 by rwa [← K_eq])
  have he : (fun s => Real.log (1-r.J t*r.lam t s^2) + Real.log (1-r.L t*r.lam t s^2)/Chart.m)
      =ᶠ[𝓝 h] (fun s => Chart.T+s) := by
    filter_upwards [show band ∈ 𝓝 h from isOpen_Ioo.mem_nhds hh] with s hs
    rw [← Q_eq,← K_eq]
    exact G.height t hs
  have hd := (hq.add (hr.div_const Chart.m)).unique (((hasDerivAt_id' h).const_add Chart.T).congr_of_eventuallyEq he)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,← Q_eq,← K_eq] at hd
  field_simp [hp,hk,Chart.m_pos.ne'] at hd
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (G.lam_pos t hh).ne') (G.den_pos t hh).ne')).mpr
  unfold den
  linear_combination -hd

theorem lam_2_neg : d2 r.lam t h < 0 := by
  rw [G.lam_2 t hh]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos Chart.m_pos) (G.Q_pos t hh)) (G.K_pos t hh))
    (mul_pos (mul_pos (by norm_num) (G.lam_pos t hh)) (G.den_pos t hh))

theorem U_1 : d1 r.U t h = d1 r.lam t h*r.B₁ t+r.lam t h*deriv r.B₁ t :=
  ((d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul
    (G.first.differentiable (by norm_num) t).hasDerivAt).deriv

theorem U_2 : d2 r.U t h = d2 r.lam t h*r.B₁ t :=
  ((d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul_const (r.B₁ t)).deriv

theorem W_1 : d1 r.W t h = d1 r.lam t h*r.B₂ t+r.lam t h*deriv r.B₂ t :=
  ((d1_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul
    (G.second.differentiable (by norm_num) t).hasDerivAt).deriv

theorem W_2 : d2 r.W t h = d2 r.lam t h*r.B₂ t :=
  ((d2_has ((G.lam_smooth t hh).differentiableAt (by norm_num))).mul_const (r.B₂ t)).deriv

theorem x_1 : d1 r.x t h = c*d1 r.U t h+e*d1 r.W t h :=
  (((d1_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul c).add
   ((d1_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul e)).deriv

theorem x_2 : d2 r.x t h = c*d2 r.U t h+e*d2 r.W t h :=
  (((d2_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul c).add
   ((d2_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul e)).deriv

theorem y_1 : d1 r.y t h = (-e)*d1 r.U t h+c*d1 r.W t h :=
  (((d1_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul (-e)).add
   ((d1_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul c)).deriv

theorem y_2 : d2 r.y t h = (-e)*d2 r.U t h+c*d2 r.W t h :=
  (((d2_has ((G.U_smooth t hh).differentiableAt (by norm_num))).const_mul (-e)).add
   ((d2_has ((G.W_smooth t hh).differentiableAt (by norm_num))).const_mul c)).deriv

end
end Whole77.Rays.Regular

namespace Whole77
noncomputable section
theorem ang_wedge (t : ℝ) {h : ℝ} (hh : h ∈ band) :
    d2 x t h*d1 y t h - d2 y t h*d1 x t h < 0 := by
  change d2 ang.x t h*d1 ang.y t h-d2 ang.y t h*d1 ang.x t h < 0
  rw [ang_good.x_1 t hh,ang_good.y_1 t hh,ang_good.x_2 t hh,ang_good.y_2 t hh,
    ang_good.U_1 t hh,ang_good.W_1 t hh,ang_good.U_2 t hh,ang_good.W_2 t hh,
    (ang_B₁ t).deriv,(ang_B₂ t).deriv]
  calc
    _ = (c^2+e^2)*(ang.J t*ang.lam t h)*d2 ang.lam t h := by unfold Rays.J; ring
    _ < 0 := by
      rw [rot,one_mul]
      exact mul_neg_of_pos_of_neg (mul_pos (ang_good.pos t) (ang_good.lam_pos t hh)) (ang_good.lam_2_neg t hh)


end
end Whole77
