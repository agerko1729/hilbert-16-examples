import Quartic75.Medium.LNPhysicalPlane
import Quartic75.Medium.LNForm
import Quartic75.Medium.LNStretchBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Orientation and the straight section below the cut -/

namespace Mid75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false

def cart (s r : ℝ) := point (r*Real.sin s) (stretch true (r*Real.cos s))
def location (s r : ℝ) := Aux.fromPlane (cart s r)

def radial (s r : ℝ) : Plane :=
  (a*Real.sin s, -a^2 * deriv (stretch true) (r*Real.cos s) * Real.cos s)

def tangent (s r d : ℝ) : Plane :=
  (a*(d*Real.sin s+r*Real.cos s),
    -a^2 * deriv (stretch true) (r*Real.cos s) * (d*Real.cos s-r*Real.sin s))

def det (s r : ℝ) := a^3*r*deriv (stretch true) (r*Real.cos s)

def speed (s r : ℝ) :=
  Aux.L (cart s r).2 ^ 2 * det s r / form (cart s r) (radial s r)

theorem L_value (X t : ℝ) : Aux.L (point X t).2 = -a^2*t := by
  unfold point Aux.L
  ring

theorem L_neg (s r : ℝ) : Aux.L (cart s r).2 < 0 := by
  rw [cart, L_value]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos a_pos)) (stretch_pos _)

theorem stretch_deficit (X Y : ℝ) :
    deficit (point X (stretch true Y)) =
      B true X (stretch true Y) + stretch true Y - (Y^3 + et true * Y) := by
  have ha := a_pos.ne'
  have he := eps_pos.ne'
  have ht := (stretch_pos Y).ne'
  have hg : Real.log (stretch true Y / eta) =
      Real.log (Aux.L (point X (stretch true Y)).2) - Real.log eps := by
    rw [L_value, neg_mul, Real.log_neg_eq_log, ← Real.log_div (mul_ne_zero (pow_ne_zero _ ha) ht) he]
    congr 1
    unfold eta
    field_simp
  rw [show et true = eta from rfl, ← stretch_eq Y, hg, deficit, B]
  change _ = (Chart.T - Aux.fstar _ _) / a^2 + _ - _
  rw [eta]
  ring

private theorem stretch_D (x : ℝ) : HasDerivAt (stretch true) (deriv (stretch true) x) x :=
  ((stretch_smooth true).differentiable (by norm_num) x).hasDerivAt

theorem radial_D (s r : ℝ) : HasDerivAt (cart s) (radial s r) r := by
  have hx := (((hasDerivAt_id' r).mul_const (Real.sin s)).const_mul a).const_add xi
  have hy := (stretch_D (r*Real.cos s)).comp r ((hasDerivAt_id' r).mul_const (Real.cos s))
  apply (hx.prodMk ((hy.const_mul (a^2)).const_sub (-(Data.d:ℝ)))).congr_deriv
  ext <;> dsimp [radial] <;> ring

theorem tangent_D {u : ℝ → ℝ} {d s : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun z => cart z (u z)) (tangent s (u s) d) s := by
  have hx := ((hu.mul (Real.hasDerivAt_sin s)).const_mul a).const_add xi
  have hy := (stretch_D (u s*Real.cos s)).comp s (hu.mul (Real.hasDerivAt_cos s))
  apply (hx.prodMk ((hy.const_mul (a^2)).const_sub (-(Data.d:ℝ)))).congr_deriv
  ext <;> dsimp [tangent]
  ring

theorem det_eq (s r d : ℝ) : wedge (radial s r) (tangent s r d) = det s r := by
  dsimp only [wedge, radial, tangent, det]
  linear_combination a^3*r*deriv (stretch true) (r*Real.cos s) * Real.sin_sq_add_cos_sq s

theorem speed_neg {s r : ℝ} (hr : 0 < r) (hf : form (cart s r) (radial s r) < 0) :
    speed s r < 0 :=
  div_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero (L_neg s r).ne)
    (mul_pos (mul_pos (pow_pos a_pos 3) hr) (stretch_deriv_pos _))) hf

theorem speed_cont {u : ℝ → ℝ} {s : ℝ} (hu : ContinuousAt u s)
    (hf : form (cart s (u s)) (radial s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed z (u z)) s := by
  have h := (stretch_smooth true).continuous
  have h' := (stretch_smooth true).continuous_deriv (by norm_num)
  have hp : ContinuousAt (fun z => cart z (u z)) s := by
    unfold cart point
    fun_prop
  have hr : ContinuousAt (fun z => radial z (u z)) s := by
    unfold radial
    fun_prop
  have hdet : ContinuousAt (fun z => det z (u z)) s := by
    unfold det
    fun_prop
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_neg s (u s)).ne) hf

theorem location_D {u : ℝ → ℝ} {s d : ℝ} (hu : HasDerivAt u d s)
    (hr : form (cart s (u s)) (radial s (u s)) < 0)
    (ht : form (cart s (u s)) (tangent s (u s) d) = 0) :
    HasDerivAt (fun z => location z (u z)) (speed s (u s) • field (location s (u s))) s := by
  have hp := physical_deriv (tangent_D hu) (L_neg s (u s)).ne hr.ne ht
  rw [det_eq] at hp
  exact hp

theorem location_period (r : ℝ) : location (2*Real.pi) r = location 0 r := by
  simp [location, cart]

/-! ## The ray at angle zero -/

def sectionZ (r : ℝ) := 1 / (-a^2 * stretch true r)

def lineFor (r : ℝ → ℝ) : Line := ⟨0, (xi,1), sectionZ ∘ r⟩

theorem sectionZ_smooth : ContDiff ℝ 1 sectionZ := by
  have h : ContDiff ℝ 1 (stretch true) := (stretch_smooth true).of_le (by norm_num)
  have hn (r : ℝ) : -a^2 * stretch true r ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ a_pos.ne')) (stretch_pos _).ne'
  unfold sectionZ
  exact contDiff_const.div (contDiff_const.mul h) hn

theorem sectionZ_pos (r : ℝ) : 0 < deriv sectionZ r := by
  have hn : -a^2 * stretch true r ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ a_pos.ne')) (stretch_pos _).ne'
  have hd : HasDerivAt sectionZ (a^2 * deriv (stretch true) r / (-a^2 * stretch true r)^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div ((stretch_D r).const_mul (-a^2)) hn).congr_deriv
    ring
  rw [hd.deriv]
  exact div_pos (mul_pos (sq_pos_of_pos a_pos) (stretch_deriv_pos _)) (sq_pos_of_ne_zero hn)

theorem mark (u : ℝ → ℝ) (x : ℝ) : (lineFor u).mark x = location 0 (u x) := by
  simp only [lineFor, Line.mark, zero_add, Function.comp_apply, location, Aux.fromPlane, cart,
    Real.sin_zero, Real.cos_zero, mul_zero, mul_one, L_value, sectionZ]
  ext <;> dsimp [point] <;> ring

/-- At the other crossing of x=xi the stretched ordinate has
negative argument. It cannot be a mark with positive radius. -/
theorem avoids {s r z : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : 0 < r) (hz : 0 < z) :
    location s r ≠ location 0 z := by
  intro he
  have hc := congrArg Aux.toPlane he
  simp only [location, Aux.to_from _ (L_neg s r).ne, Aux.to_from _ (L_neg 0 z).ne] at hc
  have hx := congrArg Prod.fst hc
  have hy := congrArg Prod.snd hc
  simp only [cart, point, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one] at hx hy
  have hs' : Real.sin s = 0 := by
    have ht : a*(r*Real.sin s) = 0 := by linarith only [hx]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left a_pos.ne')).resolve_left hr.ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with h | h | h
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 h).ne' hs').elim
    · exact h
    · have hv := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.2])
      rw [Real.sin_sub_pi, hs', neg_zero] at hv
      exact (lt_irrefl _ hv).elim
  rw [hp, Real.cos_pi, mul_neg_one] at hy
  have ht : stretch true (-r) = stretch true z :=
    mul_left_cancel₀ (pow_ne_zero 2 a_pos.ne') (sub_right_inj.mp hy)
  linarith only [stretch_mono.injective ht,hr,hz]

theorem transverse {r : ℝ} (hf : form (cart 0 r) (radial 0 r) < 0) :
    wedge (field (location 0 r)) (xi,1) ≠ 0 := by
  have hx : (cart 0 r).1 = xi := by simp [cart, point]
  have hl := (L_neg 0 r).ne
  have ha : Aux.alphaY (cart 0 r).1 (cart 0 r).2 ≠ 0 := by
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

#print axioms speed_neg
#print axioms avoids

end
end Mid75.Physical
