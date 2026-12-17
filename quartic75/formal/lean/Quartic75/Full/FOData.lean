import Quartic75.Exterior.EPConstants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Angular and projective coordinates on the full central ovals -/
namespace Full75
open Quartic75 Set
noncomputable section
set_option autoImplicit false

export Peak75 (p q d c e p_bounds q_bounds d_bounds c_bounds e_bounds p_sharp q_sharp d_sharp c_sharp e_sharp)
export Cap75 (a xi eps sigma a_bounds a_pos eps_pos sigma_pos sigma_le eps_power
  d1 d2 d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth along)
export Center75 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small sgn)

abbrev gamma : ℝ := Data.gamma
def U0 := Aux.U xi (-d)
def W0 := Aux.W xi (-d)
def J0 := U0^2+W0^2
def band : Set ℝ := Ioo (-(1/10^7)) (1/10^7)
def strip : Set ℝ := Ioo (1/10^51) (1/10^8)
def radii : Set ℝ := Ioo (61/1000) (71/1000)
def energy (C z : ℝ) := Real.log (1-z) + Real.log (1-C*z)/Chart.m
def z (C h : ℝ) := Classical.epsilon (fun r => r ∈ radii ∧ energy C r = Chart.T+h)

structure Rays where
  B₁ : ℝ → ℝ
  B₂ : ℝ → ℝ

def ang : Rays := ⟨fun t => U0*Real.sin t+W0*Real.cos t,fun t => W0*Real.sin t-U0*Real.cos t⟩
def rat : Rays := ⟨fun t => U0*(1-t^2)-2*W0*t,fun t => W0*(1-t^2)+2*U0*t⟩
def phase (t : ℝ) := Real.pi/2+2*Real.arctan t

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
end Full75

