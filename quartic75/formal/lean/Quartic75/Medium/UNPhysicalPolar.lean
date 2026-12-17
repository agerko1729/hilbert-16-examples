import Quartic75.Medium.LNPhysicalPlane
import Quartic75.Medium.LNStretchBase
import Quartic75.Medium.UNData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Orientation and the straight section above the cut -/

namespace Mid75.Upper.Physical
open Quartic75 Dynamics Set Filter Mid75.Physical
open scoped Topology
noncomputable section
set_option autoImplicit false

def cart (s r : ℝ) := point (r*Real.sin s) (stretch true (63/100+r*Real.cos s))
def location (s r : ℝ) := Aux.fromPlane (cart s r)

def radial (s r : ℝ) : Plane :=
  (Real.sin s, deriv (stretch true) (63/100+r*Real.cos s) * Real.cos s)

def tangent (s r d : ℝ) : Plane :=
  (d*Real.sin s+r*Real.cos s,
    deriv (stretch true) (63/100+r*Real.cos s) * (d*Real.cos s-r*Real.sin s))

def det (s r : ℝ) := -r*deriv (stretch true) (63/100+r*Real.cos s)

def speed (s r : ℝ) :=
  Aux.L (cart s r).2 ^ 2 * det s r / form (cart s r) (radial s r)

theorem L_value (X t : ℝ) : Aux.L (point X t).2 = t := by
  unfold point Aux.L
  ring

theorem L_pos (s r : ℝ) : 0 < Aux.L (cart s r).2 := by
  rw [cart, L_value]
  exact stretch_pos _

/-- Upper and lower energy normalizations differ by this constant. -/
def correction := (eps*Real.log eps - eps*Real.log eta)/a^2

def clear (q : Plane) := 91/100 < Chart.Q q.1 q.2 ∧ 2/100 < Chart.Kstar q.1 q.2

theorem clear_near {q : ℝ → Plane} {s : ℝ} (hq : ContinuousAt q s) (hc : clear (q s)) :
    ∀ᶠ u in 𝓝 s, clear (q u) := by
  have hz : ContinuousAt (fun u => Chart.Q (q u).1 (q u).2) s := by
    unfold Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hk : ContinuousAt (fun u => Chart.Kstar (q u).1 (q u).2) s := by
    unfold Chart.Kstar Aux.Kstar Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  exact (hz.eventually (lt_mem_nhds hc.1)).and (hk.eventually (lt_mem_nhds hc.2))

theorem F_true (X t : ℝ) (hc : clear (point X t)) :
    F true X t = Aux.fstar (point X t).1 (point X t).2 := by
  change Real.log (max (91/100) (Chart.Q _ _)) + Real.log (max (2/100) (Chart.Kstar _ _)) /
    Chart.m = Real.log (Chart.Q _ _) + (Data.nu:ℝ) * Real.log |Chart.Kstar _ _|
  rw [max_eq_right hc.1.le, max_eq_right hc.2.le, Real.log_abs]
  simp only [Data.nu, Chart.m, Rat.cast_div, Rat.cast_one]
  ring

theorem stretch_deficit (X Y : ℝ) (hc : clear (point X (stretch true Y))) :
    deficit (point X (stretch true Y)) =
      correction + (B true X (stretch true Y) + stretch true Y - (Y^3 + et true * Y)) := by
  rw [show et true = eta from rfl, ← stretch_eq Y,
    Real.log_div (stretch_pos Y).ne' eta_pos.ne', deficit, L_value, B, F_true _ _ hc,
    correction, eta]
  ring

private theorem stretch_D (x : ℝ) : HasDerivAt (stretch true) (deriv (stretch true) x) x :=
  ((stretch_smooth true).differentiable (by norm_num) x).hasDerivAt

theorem radial_D (s r : ℝ) : HasDerivAt (cart s) (radial s r) r := by
  have hx := ((hasDerivAt_id' r).mul_const (Real.sin s)).const_add xi
  have hy := (stretch_D (63/100+r*Real.cos s)).comp r
    (((hasDerivAt_id' r).mul_const (Real.cos s)).const_add (63/100))
  apply (hx.prodMk (hy.const_add (-(Data.d:ℝ)))).congr_deriv
  simp [radial]

theorem tangent_D {u : ℝ → ℝ} {d s : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun z => cart z (u z)) (tangent s (u s) d) s := by
  have hx := (hu.mul (Real.hasDerivAt_sin s)).const_add xi
  have hy := (stretch_D (63/100+u s*Real.cos s)).comp s
    ((hu.mul (Real.hasDerivAt_cos s)).const_add (63/100))
  apply (hx.prodMk (hy.const_add (-(Data.d:ℝ)))).congr_deriv
  simp [tangent,sub_eq_add_neg]

theorem det_eq (s r d : ℝ) : wedge (radial s r) (tangent s r d) = det s r := by
  dsimp only [wedge, radial, tangent, det]
  linear_combination -r*deriv (stretch true) (63/100+r*Real.cos s) * Real.sin_sq_add_cos_sq s

theorem speed_pos {s r : ℝ} (hr : 0 < r) (hf : form (cart s r) (radial s r) < 0) :
    0 < speed s r :=
  div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos (L_pos s r))
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (stretch_deriv_pos _))) hf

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
    (form_cont hp hr (L_pos s (u s)).ne') hf

theorem location_D {u : ℝ → ℝ} {s d : ℝ} (hu : HasDerivAt u d s)
    (hr : form (cart s (u s)) (radial s (u s)) < 0)
    (ht : form (cart s (u s)) (tangent s (u s) d) = 0) :
    HasDerivAt (fun z => location z (u z)) (speed s (u s) • field (location s (u s))) s := by
  have hp := physical_deriv (tangent_D hu) (L_pos s (u s)).ne' hr.ne ht
  rw [det_eq] at hp
  exact hp

theorem location_period (r : ℝ) : location (2*Real.pi) r = location 0 r := by
  simp [location, cart]

/-! ## The ray at angle zero -/

def sectionZ (r : ℝ) := 1 / stretch true (63/100+r)

def lineFor (r : ℝ → ℝ) : Line := ⟨0, (xi,1), sectionZ ∘ r⟩

theorem sectionZ_smooth : ContDiff ℝ 1 sectionZ := by
  have h : ContDiff ℝ 1 (stretch true) := (stretch_smooth true).of_le (by norm_num)
  unfold sectionZ
  exact contDiff_const.div (h.comp (contDiff_const.add contDiff_id))
    (fun r => (stretch_pos (63/100+r)).ne')

theorem sectionZ_neg (r : ℝ) : deriv sectionZ r < 0 := by
  have hz := (stretch_D (63/100+r)).comp r ((hasDerivAt_id' r).const_add (63/100))
  have hd : HasDerivAt sectionZ (-deriv (stretch true) (63/100+r) / (stretch true (63/100+r))^2)
      r := by
    apply ((hasDerivAt_const r (1:ℝ)).div hz (stretch_pos _).ne').congr_deriv
    simp
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (stretch_deriv_pos _)) (sq_pos_of_pos (stretch_pos _))

theorem mark (u : ℝ → ℝ) (x : ℝ) : (lineFor u).mark x = location 0 (u x) := by
  simp only [lineFor, Line.mark, zero_add, Function.comp_apply, location, Aux.fromPlane, cart,
    Real.sin_zero, Real.cos_zero, mul_zero, mul_one, L_value, sectionZ]
  ext <;> dsimp [point] <;> ring

theorem avoids {s r z : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : 0 < r) (hz : 0 < z) :
    location s r ≠ location 0 z := by
  intro he
  have hc := congrArg Aux.toPlane he
  simp only [location, Aux.to_from _ (L_pos s r).ne', Aux.to_from _ (L_pos 0 z).ne'] at hc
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
  have ht := stretch_mono.injective (add_left_cancel hy)
  linarith only [ht,hr,hz]

theorem transverse {r : ℝ} (hf : form (cart 0 r) (radial 0 r) < 0) :
    wedge (field (location 0 r)) (xi,1) ≠ 0 := by
  have hx : (cart 0 r).1 = xi := by simp [cart, point]
  have hl := (L_pos 0 r).ne'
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

#print axioms speed_pos
#print axioms avoids

end
end Mid75.Upper.Physical
