import Quartic75.Center.CCPhysicalPlane
import Quartic75.Center.CCStretch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Orientation and the straight sections of the two angular charts -/

namespace Center75.Physical
open Quartic75 Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool}

def cart (j : Bool) (s r : ℝ) := point j (r*Real.sin s) (stretch true (offset j+r*Real.cos s))
def location (j : Bool) (s r : ℝ) := Aux.fromPlane (cart j s r)

def radial (j : Bool) (s r : ℝ) : Plane :=
  (Real.sin s, sgn j * (deriv (stretch true) (offset j+r*Real.cos s) * Real.cos s))

def tangent (j : Bool) (s r d : ℝ) : Plane :=
  (d*Real.sin s+r*Real.cos s,
    sgn j * (deriv (stretch true) (offset j+r*Real.cos s) * (d*Real.cos s-r*Real.sin s)))

def det (j : Bool) (s r : ℝ) := -sgn j*r*deriv (stretch true) (offset j+r*Real.cos s)

def speed (j : Bool) (s r : ℝ) :=
  Aux.L (cart j s r).2 ^ 2 * det j s r / form (cart j s r) (radial j s r)

theorem L_ne (j : Bool) (s r : ℝ) : Aux.L (cart j s r).2 ≠ 0 := by
  rw [cart, L_value]
  exact mul_ne_zero (sgn_ne j) (stretch_pos _).ne'

theorem location_side (j : Bool) (s r : ℝ) :
    if j then 0 < (location j s r).2 else (location j s r).2 < 0 := by
  have hz : (location j s r).2 = 1 / (sgn j * stretch true (offset j+r*Real.cos s)) := by
    rw [location, Aux.fromPlane, cart, L_value]
  rw [hz]
  cases j
  · exact one_div_neg.mpr (mul_neg_of_neg_of_pos (by norm_num [sgn]) (stretch_pos _))
  · exact one_div_pos.mpr (mul_pos (by norm_num [sgn]) (stretch_pos _))

theorem stretch_deficit (j : Bool) (X Y : ℝ) (hc : clear (point j X (stretch true Y))) :
    deficit (point j X (stretch true Y)) =
      B j true X (stretch true Y) + stretch true Y - (Y^3 + et true * Y) := by
  rw [show et true = eta from rfl, ← stretch_eq Y,
    Real.log_div (stretch_pos Y).ne' eta_pos.ne', deficit,
    ← Real.log_abs (Aux.L _), L_abs _ _ _ (stretch_pos Y).le, B, F_true _ _ _ hc, eta]
  ring

private theorem stretch_D (x : ℝ) : HasDerivAt (stretch true) (deriv (stretch true) x) x :=
  ((stretch_smooth true).differentiable (by norm_num) x).hasDerivAt

theorem radial_D (j : Bool) (s r : ℝ) : HasDerivAt (cart j s) (radial j s r) r := by
  have hx := ((hasDerivAt_id' r).mul_const (Real.sin s)).const_add xi
  have hy := (stretch_D (offset j+r*Real.cos s)).comp r
    (((hasDerivAt_id' r).mul_const (Real.cos s)).const_add (offset j))
  apply (hx.prodMk ((hy.const_mul (sgn j)).const_add (-(Data.d:ℝ)))).congr_deriv
  simp [radial]

theorem tangent_D (j : Bool) {u : ℝ → ℝ} {d s : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun z => cart j z (u z)) (tangent j s (u s) d) s := by
  have hx := (hu.mul (Real.hasDerivAt_sin s)).const_add xi
  have hy := (stretch_D (offset j+u s*Real.cos s)).comp s
    ((hu.mul (Real.hasDerivAt_cos s)).const_add (offset j))
  apply (hx.prodMk ((hy.const_mul (sgn j)).const_add (-(Data.d:ℝ)))).congr_deriv
  simp [tangent, sub_eq_add_neg]

theorem det_eq (j : Bool) (s r d : ℝ) :
    wedge (radial j s r) (tangent j s r d) = det j s r := by
  dsimp only [wedge, radial, tangent, det]
  linear_combination -sgn j*r*deriv (stretch true) (offset j+r*Real.cos s) * Real.sin_sq_add_cos_sq s

theorem speed_side {s r : ℝ} (hr : 0 < r) (hf : form (cart j s r) (radial j s r) < 0) :
    if j then 0 < speed j s r else speed j s r < 0 := by
  have hl := sq_pos_of_ne_zero (L_ne j s r)
  have hd := stretch_deriv_pos (offset j+r*Real.cos s)
  cases j
  · exact div_neg_of_pos_of_neg (mul_pos hl (mul_pos (mul_pos (by norm_num [sgn]) hr) hd)) hf
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hl
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num [sgn]) hr) hd)) hf

theorem speed_cont {u : ℝ → ℝ} {s : ℝ} (hu : ContinuousAt u s)
    (hf : form (cart j s (u s)) (radial j s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed j z (u z)) s := by
  have h := (stretch_smooth true).continuous
  have h' := (stretch_smooth true).continuous_deriv (by norm_num)
  have hp : ContinuousAt (fun z => cart j z (u z)) s := by
    unfold cart point
    fun_prop
  have hr : ContinuousAt (fun z => radial j z (u z)) s := by
    unfold radial
    fun_prop
  have hdet : ContinuousAt (fun z => det j z (u z)) s := by
    unfold det
    fun_prop
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_ne j s (u s))) hf

theorem location_D {u : ℝ → ℝ} {s d : ℝ} (hu : HasDerivAt u d s)
    (hr : form (cart j s (u s)) (radial j s (u s)) < 0)
    (ht : form (cart j s (u s)) (tangent j s (u s) d) = 0) :
    HasDerivAt (fun z => location j z (u z))
      (speed j s (u s) • field (location j s (u s))) s := by
  have hp := physical_deriv (tangent_D j hu) (L_ne j s (u s)) hr.ne ht
  rw [det_eq] at hp
  exact hp

theorem location_period (j : Bool) (r : ℝ) :
    location j (2*Real.pi) r = location j 0 r := by simp [location, cart]

/-! ## The ray at angle zero -/

def sectionZ (j : Bool) (r : ℝ) := 1 / (sgn j * stretch true (offset j+r))

def lineFor (j : Bool) (r : ℝ → ℝ) : Line := ⟨0, (xi,1), sectionZ j ∘ r⟩

theorem sectionZ_smooth (j : Bool) : ContDiff ℝ 1 (sectionZ j) := by
  have h : ContDiff ℝ 1 (stretch true) := (stretch_smooth true).of_le (by norm_num)
  unfold sectionZ
  exact contDiff_const.div (contDiff_const.mul (h.comp (contDiff_const.add contDiff_id)))
    (fun r => mul_ne_zero (sgn_ne j) (stretch_pos (offset j+r)).ne')

theorem sectionZ_regular (j : Bool) (r : ℝ) : deriv (sectionZ j) r ≠ 0 := by
  have hz := (stretch_D (offset j+r)).comp r ((hasDerivAt_id' r).const_add (offset j))
  have hn := mul_ne_zero (sgn_ne j) (stretch_pos (offset j+r)).ne'
  have hd : HasDerivAt (sectionZ j)
      (-(sgn j * deriv (stretch true) (offset j+r)) / (sgn j * stretch true (offset j+r))^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div (hz.const_mul (sgn j)) hn).congr_deriv
    simp
  rw [hd.deriv]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sgn_ne j) (stretch_deriv_pos _).ne'))
    (pow_ne_zero _ hn)

theorem sectionZ_injective (j : Bool) : Function.Injective (sectionZ j) := by
  intro x y he
  simp only [sectionZ, one_div, inv_inj] at he
  exact add_left_cancel (stretch_mono.injective (mul_left_cancel₀ (sgn_ne j) he))

theorem mark (j : Bool) (u : ℝ → ℝ) (x : ℝ) :
    (lineFor j u).mark x = location j 0 (u x) := by
  simp only [lineFor, Line.mark, zero_add, Function.comp_apply, location, Aux.fromPlane, cart,
    Real.sin_zero, Real.cos_zero, mul_zero, mul_one, L_value, sectionZ]
  ext <;> dsimp [point] <;> ring

theorem avoids {s r z : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : 0 < r) (hz : 0 < z) :
    location j s r ≠ location j 0 z := by
  intro he
  have hc := congrArg Aux.toPlane he
  simp only [location, Aux.to_from _ (L_ne j s r), Aux.to_from _ (L_ne j 0 z)] at hc
  have hx := congrArg Prod.fst hc
  have hy := congrArg Prod.snd hc
  simp only [cart, point, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one] at hx hy
  have hs' : Real.sin s = 0 := by
    have ht : r*Real.sin s = 0 := by linarith only [hx]
    exact (mul_eq_zero.mp ht).resolve_left hr.ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with h | h | h
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 h).ne' hs').elim
    · exact h
    · have hv := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.2])
      rw [Real.sin_sub_pi, hs', neg_zero] at hv
      exact (lt_irrefl _ hv).elim
  rw [hp, Real.cos_pi, mul_neg_one] at hy
  have ht := stretch_mono.injective (mul_left_cancel₀ (sgn_ne j) (add_left_cancel hy))
  linarith only [ht,hr,hz]

theorem transverse {r : ℝ} (hf : form (cart j 0 r) (radial j 0 r) < 0) :
    wedge (field (location j 0 r)) (xi,1) ≠ 0 := by
  have hx : (cart j 0 r).1 = xi := by simp [cart, point]
  have hl := L_ne j 0 r
  have ha : Aux.alphaY (cart j 0 r).1 (cart j 0 r).2 ≠ 0 := by
    intro he
    rw [form, Aux.alpha_linear, he] at hf
    simp [radial] at hf
  unfold location
  rw [field_from _ hl]
  have hid : ∀ b c l : ℝ, wedge
      ((1/l)^4*(-xi*b-l*c),(1/l)^4*(-b)) (xi,1) = -(1/l)^4*l*c := by
    intros
    unfold wedge
    ring
  rw [hx, hid]
  rw [hx] at ha
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (one_div_ne_zero hl))) hl) ha

#print axioms speed_side
#print axioms avoids

end
end Center75.Physical
