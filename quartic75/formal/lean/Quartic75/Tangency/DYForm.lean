import Quartic75.Tangency.DYBox
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reduction of the short-chord differential for the fixed field

The path coordinates are the rotated coordinates of Quartic75.Aux.
The same primitive is subtracted on the wall and on a level arc.
-/

namespace Dyadic.ChordForm
open Quartic75 Filter Set
open scoped Topology
noncomputable section

def height (u w : ℝ) := Real.log (Aux.Q u w) + Real.log (Aux.K u w) / Chart.m

def df (u w i j : ℝ) :=
  Aux.dQ u w i j / Aux.Q u w + (Aux.dK u w i j / Aux.K u w) / Chart.m

def E (z u w : ℝ) := Aux.A1 z * w - Aux.A2 z * u

def primitive (u w : ℝ) := E (Aux.Q u w) u w / (Aux.Q u w * Aux.K u w)

def H (a b c z : ℝ) :=
  (Chart.m-1)*a + Chart.m*b*z + (Chart.m+3/2)*c*z^2

def H₁ (z : ℝ) := H Data.a0 Data.a1 Data.a2 z
def H₂ (z : ℝ) := H Data.a3 Data.a4 Data.a5 z

def F (x u w : ℝ) :=
  (Chart.m * (E (Aux.Q u w) u w - Data.g * Aux.K u w) - Aux.T x) /
    (Aux.Q u w * Aux.K u w)

def dzCoeff (z k u w : ℝ) :=
  (Data.g : ℝ)*Chart.m/z^2 - (H₁ z*w-H₂ z*u)/(z^2*k)

def psi (x u w i j : ℝ) :=
  (Aux.omega u w i j - Aux.T x * df u w i j) / (Aux.Q u w * Aux.K u w)

variable {U W : ℝ → ℝ} {t i j : ℝ}

theorem Q_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t) :
    HasDerivAt (fun s => Aux.Q (U s) (W s)) (Aux.dQ (U t) (W t) i j) t := by
  convert (((hasDerivAt_const t (1:ℝ)).sub (hu.pow 2)).sub (hw.pow 2)) using 1
  simp [Aux.dQ]
  ring

theorem K_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t) :
    HasDerivAt (fun s => Aux.K (U s) (W s)) (Aux.dK (U t) (W t) i j) t := by
  convert (((hasDerivAt_const t (1:ℝ)).sub ((hu.pow 2).const_mul (Data.p:ℝ))).sub
    ((hw.pow 2).const_mul (Data.q:ℝ))) using 1
  simp [Aux.dK]
  ring

theorem height_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : Aux.Q (U t) (W t) ≠ 0) (hk : Aux.K (U t) (W t) ≠ 0) :
    HasDerivAt (fun s => height (U s) (W s)) (df (U t) (W t) i j) t :=
  ((Q_deriv hu hw).log hz).add (((K_deriv hu hw).log hk).div_const Chart.m)

private theorem quadratic_deriv {Z : ℝ → ℝ} {z' : ℝ} (hz : HasDerivAt Z z' t)
    (a b c : ℝ) :
    HasDerivAt (fun s => a + b*Z s + c*(Z s)^2) ((b+2*c*Z t)*z') t := by
  apply (((hasDerivAt_const t a).add (hz.const_mul b)).add
    ((hz.pow 2).const_mul c)).congr_deriv
  simp
  ring

/-- The difference between the original and reduced differentials is
the actual derivative of E/(QK) on either path. The wall correction
vanishes whenever the path has constant height. -/
theorem primitive_deriv (x : ℝ) (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : Aux.Q (U t) (W t) ≠ 0) (hk : Aux.K (U t) (W t) ≠ 0) :
    HasDerivAt (fun s => primitive (U s) (W s))
      (psi x (U t) (W t) i j -
        (F x (U t) (W t) * df (U t) (W t) i j +
         dzCoeff (Aux.Q (U t) (W t)) (Aux.K (U t) (W t)) (U t) (W t) *
           Aux.dQ (U t) (W t) i j)) t := by
  have hz' := Q_deriv hu hw
  have hk' := K_deriv hu hw
  have ha := quadratic_deriv hz' Data.a0 Data.a1 Data.a2
  have hb := quadratic_deriv hz' Data.a3 Data.a4 Data.a5
  apply (((ha.mul hw).sub (hb.mul hu)).div (hz'.mul hk') (mul_ne_zero hz hk)).congr_deriv
  dsimp only [psi, F, E, df, dzCoeff, H₁, H₂, H, Aux.omega, Aux.A1, Aux.A2,
    Pi.mul_apply, Pi.sub_apply]
  generalize Aux.Q (U t) (W t) = z at hz ⊢
  generalize Aux.K (U t) (W t) = k at hk ⊢
  have hm := Chart.m_pos.ne'
  field_simp
  ring

def wallU (x : ℝ) := Aux.U x (-Data.d)
def wallW (x : ℝ) := Aux.W x (-Data.d)
def wallF (x : ℝ) := F x (wallU x) (wallW x)
def wallPsi (x : ℝ) := psi x (wallU x) (wallW x) Data.c Data.e
def arcPsi (U W : ℝ → ℝ) (x : ℝ) :=
  Aux.omega (U x) (W x) (deriv U x) (deriv W x) /
    (Aux.Q (U x) (W x) * Aux.K (U x) (W x))

theorem wallU_deriv (x : ℝ) : HasDerivAt wallU (Data.c : ℝ) x := by
  unfold wallU Aux.U
  simpa using ((hasDerivAt_id x).const_mul (Data.c:ℝ)).sub_const ((Data.e:ℝ) * (-Data.d))

theorem wallW_deriv (x : ℝ) : HasDerivAt wallW (Data.e : ℝ) x := by
  unfold wallW Aux.W
  simpa using ((hasDerivAt_id x).const_mul (Data.e:ℝ)).add_const ((Data.c:ℝ) * (-Data.d))

theorem wall_height_deriv {x : ℝ} (hz : Contact.Q x ≠ 0) (hk : Contact.K x ≠ 0) :
    HasDerivAt Contact.height (df (wallU x) (wallW x) Data.c Data.e) x :=
  height_deriv (wallU_deriv x) (wallW_deriv x) hz hk

theorem wall_Q_deriv (x : ℝ) : HasDerivAt Contact.Q (-2*x) x := by
  apply (Q_deriv (wallU_deriv x) (wallW_deriv x)).congr_deriv
  unfold Aux.dQ wallU wallW Aux.U Aux.W
  linear_combination -2*x * Chart.unit_rotation

theorem wall_deriv {x : ℝ} (hz : Contact.Q x ≠ 0) (hk : Contact.K x ≠ 0) :
    HasDerivAt (fun s => primitive (wallU s) (wallW s))
      (wallPsi x - (wallF x * deriv Contact.height x +
        dzCoeff (Contact.Q x) (Contact.K x) (wallU x) (wallW x) * (-2*x))) x := by
  have h := primitive_deriv x (wallU_deriv x) (wallW_deriv x) hz hk
  have hq := (Q_deriv (wallU_deriv x) (wallW_deriv x)).unique (wall_Q_deriv x)
  rw [hq, ← (wall_height_deriv hz hk).deriv] at h
  exact h

/-- No wall correction is needed on the level arc. -/
theorem arc_deriv {x h : ℝ} (hu : DifferentiableAt ℝ U x) (hw : DifferentiableAt ℝ W x)
    (hz : Aux.Q (U x) (W x) ≠ 0) (hk : Aux.K (U x) (W x) ≠ 0)
    (hf : (fun s => height (U s) (W s)) =ᶠ[𝓝 x] fun _ => h) :
    HasDerivAt (fun s => primitive (U s) (W s))
      (arcPsi U W x - dzCoeff (Aux.Q (U x) (W x)) (Aux.K (U x) (W x)) (U x) (W x) *
        Aux.dQ (U x) (W x) (deriv U x) (deriv W x)) x := by
  have hd := (height_deriv hu.hasDerivAt hw.hasDerivAt hz hk).unique
    ((hasDerivAt_const x h).congr_of_eventuallyEq hf)
  have hp := primitive_deriv x hu.hasDerivAt hw.hasDerivAt hz hk
  simpa only [psi, arcPsi, hd, mul_zero, sub_zero, zero_add] using hp

/-! ## The fixed-sign radicals -/

def delta : ℝ := (Data.q : ℝ) - Data.p

theorem delta_pos : 0 < delta := by
  unfold delta
  linarith only [Chart.q_bounds.1, Chart.p_bounds.2]

theorem xi_range : Contact.xi ∈ Ioo (3/1000:ℝ) (1/200) := by
  have hl : 3*S < 1000*xiBox.lo := by decide +kernel
  have hr : 200 * xiBox.hi < S := by decide +kernel
  have hl' : (3:ℝ)*S < 1000*xiBox.lo := by exact_mod_cast hl
  have hr' : (200:ℝ) * xiBox.hi < S := by exact_mod_cast hr
  have h := Contact.xi_within
  constructor
  · apply lt_of_mul_lt_mul_left _ S_pos.le
    linarith only [h.1, hl']
  · apply lt_of_mul_lt_mul_left _ S_pos.le
    linarith only [h.2, hr']

private theorem wall_bounds {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/100) :
    93/100 < Contact.Q x ∧ 9/100 < Contact.K x := by
  have h : 93/100 < Contact.Q x := by
    rw [Contact.Q, Chart.Q_formula]
    nlinarith only [Chart.d_bounds.1, Chart.d_bounds.2, hl, hu]
  have hp : (Data.p:ℝ) ≤ 13 := by linarith only [Chart.p_bounds.2]
  have hq : (Data.q:ℝ) ≤ 13 := by linarith only [Chart.q_bounds.2]
  refine ⟨h, ?_⟩
  change 93/100 < 1 - (wallU x)^2 - (wallW x)^2 at h
  change 9/100 < 1 - Data.p * (wallU x)^2 - Data.q * (wallW x)^2
  linarith only [h, mul_le_mul_of_nonneg_right hp (sq_nonneg (wallU x)),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (wallW x))]

theorem admissible {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/100) :
    0 < Contact.Q x ∧ 0 < Contact.K x := by
  obtain ⟨hq,hk⟩ := wall_bounds hl hu
  exact ⟨lt_trans (by norm_num) hq, lt_trans (by norm_num) hk⟩

theorem wall_signs {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/100)) :
    0 < wallU x ∧ wallW x < 0 := by
  have hc : (0:ℝ) < Data.c := lt_trans (by norm_num) Chart.rotation_bounds.1
  have he : (0:ℝ) < Data.e := lt_trans (by norm_num) Chart.rotation_bounds.2.2.1
  have hd : (0:ℝ) < Data.d := lt_trans (by norm_num) Chart.d_bounds.1
  unfold wallU wallW Aux.U Aux.W
  constructor
  · linarith only [mul_nonneg hc.le hx.1, mul_pos he hd]
  · have h1 := mul_le_mul Chart.rotation_bounds.2.2.2.le hx.2 hx.1 (by norm_num)
    have h2 := mul_le_mul Chart.rotation_bounds.1.le Chart.d_bounds.1.le (by norm_num) hc.le
    linarith only [h1, h2]

def offset (v x : ℝ) := Contact.height x - Chord.energy Chart.T v

theorem offset_eq (v x : ℝ) :
    offset v x = v^2 + Contact.height x - Contact.height Contact.xi := by
  rw [Contact.xi_height, offset, Chord.energy]
  ring

/-- Matching Q and the height determines K on the arc. -/
theorem arc_K {v x u w : ℝ}
    (hz : Aux.Q u w = Contact.Q x) (hf : height u w = Chord.energy Chart.T v)
    (hk : 0 < Aux.K u w) (hk' : 0 < Contact.K x) :
    Aux.K u w = Contact.K x * Real.exp (-(Chart.m * offset v x)) := by
  have hlog : Real.log (Aux.K u w) =
      Real.log (Contact.K x) + -(Chart.m * offset v x) := by
    unfold offset
    rw [← hf, height, hz, Contact.height]
    have hm := Chart.m_pos.ne'
    field_simp
    ring
  rw [← Real.exp_log hk, hlog, Real.exp_add, Real.exp_log hk']

theorem conic_differences {u w a b : ℝ} (hz : Aux.Q a b = Aux.Q u w) :
    delta * (a^2-u^2) = Aux.K a b - Aux.K u w ∧
    (-delta) * (b^2-w^2) = Aux.K a b - Aux.K u w := by
  unfold Aux.Q at hz
  unfold delta Aux.K
  constructor
  · linear_combination -(Data.q:ℝ) * hz
  · linear_combination -(Data.p:ℝ) * hz

/-- Use d=delta for U and d=-delta for W. -/
def radical (d X K h : ℝ) :=
  X/K * Real.exp h * Real.sqrt (1 + K/(d*X^2)*(Real.exp (-h)-1))

private theorem radical_id {d X K h A k : ℝ}
    (hd : d ≠ 0) (hx : X ≠ 0) (hK : K ≠ 0) (hs : 0 ≤ A / X)
    (hk : k = K * Real.exp (-h)) (he : d*(A^2-X^2) = k-K) :
    A/k = radical d X K h := by
  have ht : 1 + K/(d*X^2)*(Real.exp (-h)-1) = (A/X)^2 := by
    rw [hk] at he
    field_simp
    linear_combination -he
  rw [radical, ht, Real.sqrt_sq hs, hk, Real.exp_neg]
  have hh := Real.exp_ne_zero h
  field_simp

theorem arc_radicals {v x u w : ℝ}
    (hz : Aux.Q u w = Contact.Q x) (hf : height u w = Chord.energy Chart.T v)
    (hk : 0 < Aux.K u w) (hk' : 0 < Contact.K x)
    (hu : 0 < wallU x) (hw : wallW x < 0) (hua : 0 < u) (hwa : w < 0) :
    u / Aux.K u w = radical delta (wallU x) (Contact.K x) (Chart.m * offset v x) ∧
    w / Aux.K u w = radical (-delta) (wallW x) (Contact.K x) (Chart.m * offset v x) := by
  have hka := arc_K hz hf hk hk'
  obtain ⟨hU,hW⟩ := conic_differences (u := wallU x) (w := wallW x) hz
  exact ⟨radical_id delta_pos.ne' hu.ne' hk'.ne' (div_pos hua hu).le hka hU,
    radical_id (neg_ne_zero.mpr delta_pos.ne') hw.ne hk'.ne'
      (div_pos_of_neg_of_neg hwa hw).le hka hW⟩

/-! ## Integrating the wall minus the level arc -/

/-- The analytic expression to be expanded in powers of the height excess y.
The term with the derivative of wallF comes from integration by parts. -/
def integrand (x y : ℝ) :=
  let z := Contact.Q x
  let k := Contact.K x
  let i := wallU x
  let j := wallW x
  (-deriv wallF x) * y + (-2*x)/z^2 *
    (H₁ z * (radical (-delta) j k (Chart.m*y) - j/k) -
     H₂ z * (radical delta i k (Chart.m*y) - i/k))

theorem integrand_zero (x : ℝ) : integrand x 0 = 0 := by
  simp [integrand, radical]

def endpoint (U W : ℝ → ℝ) (v x : ℝ) :=
  primitive (wallU x) (wallW x) - primitive (U x) (W x) + wallF x * offset v x

theorem wallF_smooth {x : ℝ} (hz : Contact.Q x ≠ 0) (hk : Contact.K x ≠ 0) :
    ContDiffAt ℝ 1 wallF x := by
  have hd := mul_ne_zero hz hk
  unfold wallF F E Aux.T Aux.A1 Aux.A2 Aux.Q Aux.K wallU wallW Aux.U Aux.W
  fun_prop (disch := assumption)

/-- With common Q as coordinate, the Gm dz/z² terms cancel. -/
theorem combined_deriv {v x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/100))
    (hu : DifferentiableAt ℝ U x) (hw : DifferentiableAt ℝ W x)
    (hs : 0 < U x ∧ W x < 0) (hk : 0 < Aux.K (U x) (W x))
    (hz : (fun y => Aux.Q (U y) (W y)) =ᶠ[𝓝 x] Contact.Q)
    (hf : (fun y => height (U y) (W y)) =ᶠ[𝓝 x] fun _ => Chord.energy Chart.T v) :
    HasDerivAt (endpoint U W v)
      (wallPsi x - arcPsi U W x - integrand x (offset v x)) x := by
  obtain ⟨hz',hk'⟩ := admissible hx.1 hx.2
  obtain ⟨hU,hW⟩ := wall_signs hx
  have heq : Aux.Q (U x) (W x) = Contact.Q x := hz.eq_of_nhds
  have hdq := (Q_deriv hu.hasDerivAt hw.hasDerivAt).unique
    ((wall_Q_deriv x).congr_of_eventuallyEq hz)
  have hw' := wall_deriv hz'.ne' hk'.ne'
  have ha := arc_deriv hu hw (heq.symm ▸ hz'.ne') hk.ne' hf
  rw [heq, hdq] at ha
  have ho : HasDerivAt (offset v) (deriv Contact.height x) x :=
    (wall_height_deriv hz'.ne' hk'.ne').differentiableAt.hasDerivAt.sub_const _
  have hF := (wallF_smooth hz'.ne' hk'.ne').differentiableAt_one.hasDerivAt
  obtain ⟨hUr,hWr⟩ := arc_radicals heq hf.eq_of_nhds hk hk' hU hW hs.1 hs.2
  apply ((hw'.sub ha).add (hF.mul ho)).congr_deriv
  simp only [integrand, ← hUr, ← hWr, dzCoeff, div_eq_mul_inv, mul_inv_rev]
  ring

theorem endpoint_zero {v x : ℝ} (hu : U x = wallU x) (hw : W x = wallW x)
    (hf : height (U x) (W x) = Chord.energy Chart.T v) :
    endpoint U W v x = 0 := by
  rw [hu, hw] at hf
  change Contact.height x = Chord.energy Chart.T v at hf
  simp only [endpoint, hu, hw, offset, hf, sub_self, mul_zero, add_zero]

private theorem deriv_cont {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x :=
  (hf.derivWithin (m := 0) (by simp)).continuousAt

private theorem polynomial_cont {x : ℝ} (hu : ContinuousAt U x) (hw : ContinuousAt W x) :
    ContinuousAt (fun y => Aux.Q (U y) (W y)) x ∧
    ContinuousAt (fun y => Aux.K (U y) (W y)) x := by
  unfold Aux.Q Aux.K
  constructor <;> fun_prop

theorem wall_cont {x v : ℝ} (hx : x ∈ Icc (0:ℝ) (1/100)) :
    ContinuousAt wallPsi x ∧ ContinuousAt (fun y => integrand y (offset v y)) x := by
  obtain ⟨hq,hk⟩ := admissible hx.1 hx.2
  obtain ⟨hu,hw⟩ := wall_signs hx
  have hc := (wallU_deriv x).continuousAt
  have he := (wallW_deriv x).continuousAt
  obtain ⟨hq',hk'⟩ := polynomial_cont hc he
  have hz : ContinuousAt Contact.Q x := hq'
  have hkw : ContinuousAt Contact.K x := hk'
  have hQt : Aux.Q (wallU x) (wallW x) ≠ 0 := hq.ne'
  have hKt : Aux.K (wallU x) (wallW x) ≠ 0 := hk.ne'
  have hfp := deriv_cont (wallF_smooth hq.ne' hk.ne')
  have hOff : ContinuousAt (offset v) x :=
    ((wall_height_deriv hq.ne' hk.ne').sub_const _).continuousAt
  have hm := Chart.m_pos
  have hd := delta_pos
  constructor
  · unfold wallPsi psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
    fun_prop (disch := positivity)
  · have hwd := mul_ne_zero (neg_ne_zero.mpr hd.ne') (pow_ne_zero 2 hw.ne)
    dsimp only [integrand, radical, H₁, H₂, H]
    fun_prop (disch := first | assumption | positivity)

private theorem arc_cont {x : ℝ} (hu : ContDiffAt ℝ 1 U x) (hw : ContDiffAt ℝ 1 W x)
    (hq : Aux.Q (U x) (W x) ≠ 0) (hk : Aux.K (U x) (W x) ≠ 0) :
    ContinuousAt (arcPsi U W) x := by
  have hu' := hu.continuousAt
  have hw' := hw.continuousAt
  have hi := deriv_cont hu
  have hj := deriv_cont hw
  obtain ⟨hq',hk'⟩ := polynomial_cont hu' hw'
  unfold arcPsi Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK
  fun_prop (disch := positivity)

open MeasureTheory

/-- For C¹ paths matching the wall at both ends and parameterized by
the same Q, the wall integral plus the reversed arc integral reduces
exactly to a scalar integral. Only the fixed positive-U, negative-W
branch in the wall neighborhood of the tangency is used. -/
theorem chord_integral {a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/100)
    (hU : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 U x) (hW : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 W x)
    (hs : ∀ x ∈ Icc a b, 0 < U x ∧ W x < 0) (hk : ∀ x ∈ Icc a b, 0 < Aux.K (U x) (W x))
    (hq : ∀ x ∈ Icc a b, Aux.Q (U x) (W x) = Contact.Q x)
    (hf : ∀ x ∈ Icc a b, height (U x) (W x) = Chord.energy Chart.T v)
    (hl : U a = wallU a ∧ W a = wallW a) (hr : U b = wallU b ∧ W b = wallW b) :
    (∫ x in a..b, wallPsi x) + (∫ x in b..a, arcPsi U W x) =
      ∫ x in a..b, integrand x (offset v x) := by
  have dom {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Icc (0:ℝ) (1/100) :=
    ⟨ha.trans hx.1, hx.2.trans hb⟩
  have qpos {x : ℝ} (hx : x ∈ Icc a b) : 0 < Aux.Q (U x) (W x) := by
    rw [hq x hx]
    exact (admissible (dom hx).1 (dom hx).2).1
  have hcont : ContinuousOn (endpoint U W v) (Icc a b) := by
    intro x hx
    obtain ⟨hq',hk'⟩ := admissible (dom hx).1 (dom hx).2
    have hp := (wall_deriv hq'.ne' hk'.ne').continuousAt
    have hp' := (primitive_deriv x (hU x hx).differentiableAt_one.hasDerivAt
      (hW x hx).differentiableAt_one.hasDerivAt (qpos hx).ne' (hk x hx).ne').continuousAt
    have hOff : ContinuousAt (offset v) x :=
      ((wall_height_deriv hq'.ne' hk'.ne').sub_const _).continuousAt
    exact ((hp.sub hp').add
      ((wallF_smooth hq'.ne' hk'.ne').continuousAt.mul hOff)).continuousWithinAt
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (endpoint U W v)
      (wallPsi x - arcPsi U W x - integrand x (offset v x)) x := by
    intro x hx
    have hh := Ioo_subset_Icc_self hx
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Icc a b := Icc_mem_nhds hx.1 hx.2
    exact combined_deriv (dom hh) (hU x hh).differentiableAt_one (hW x hh).differentiableAt_one
      (hs x hh) (hk x hh) (hn.mono hq) (hn.mono hf)
  have iw : IntervalIntegrable wallPsi volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (fun _ hx => (wall_cont (v := v) (dom hx)).1.continuousWithinAt)
  have ia : IntervalIntegrable (arcPsi U W) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (fun x hx => (arc_cont (hU x hx) (hW x hx) (qpos hx).ne' (hk x hx).ne').continuousWithinAt)
  have ir : IntervalIntegrable (fun x => integrand x (offset v x)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (fun _ hx => (wall_cont (v := v) (dom hx)).2.continuousWithinAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hd ((iw.sub ia).sub ir)
  rw [endpoint_zero hl.1 hl.2 (hf a ⟨le_rfl, hab⟩),
      endpoint_zero hr.1 hr.2 (hf b ⟨hab, le_rfl⟩), sub_self,
      intervalIntegral.integral_sub (iw.sub ia) ir, intervalIntegral.integral_sub iw ia] at h
  rw [intervalIntegral.integral_symm a b]
  linarith only [h]

/-! ## Wall contacts on the real interval of short chords -/

private theorem strict_tangent {x y : ℝ} (hq : 0 < Contact.Q x) (hk : 0 < Contact.K x)
    (hq' : 0 < Contact.Q y) (hk' : 0 < Contact.K y) (hxy : y ≠ x) :
    Contact.height y < Contact.height x +
      (y-x) * (2 * Contact.R x / (Contact.Q x * Contact.K x * Chart.m)) := by
  have hm := Chart.m_pos
  have ha := Contact.a_pos
  have qp : Contact.Q y = Contact.Q x - 2*x*(y-x) - (y-x)^2 := by
    simp only [Contact.Q, Chart.Q_formula]
    ring
  have kp : Contact.K y = Contact.K x + 2*(Contact.b-Contact.a*x)*(y-x) -
      Contact.a*(y-x)^2 := by
    unfold Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
    ring
  have hid : (Contact.Q y / Contact.Q x - 1) + (Contact.K y / Contact.K x - 1) / Chart.m =
      (y-x) * (2 * Contact.R x / (Contact.Q x * Contact.K x * Chart.m)) -
      (y-x)^2 * (1 / Contact.Q x + Contact.a / (Contact.K x * Chart.m)) := by
    rw [qp, kp, Contact.R]
    field_simp
    ring
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hp : 0 < (y-x)^2 * (1 / Contact.Q x + Contact.a / (Contact.K x * Chart.m)) :=
    by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq' hq)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hk' hk)
  rw [Real.log_div hq'.ne' hq.ne'] at h1
  rw [Real.log_div hk'.ne' hk.ne'] at h2
  have hh := add_le_add h1 (div_le_div_of_nonneg_right h2 hm.le)
  rw [hid, sub_div] at hh
  unfold Contact.height
  linarith only [hh, hp]

private theorem height_between {x y z H : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : 0 < Contact.Q x ∧ 0 < Contact.K x) (hy : 0 < Contact.Q y ∧ 0 < Contact.K y)
    (hz : 0 < Contact.Q z ∧ 0 < Contact.K z)
    (hl : H ≤ Contact.height x) (hr : H ≤ Contact.height z) :
    H < Contact.height y := by
  rcases le_total 0 (2 * Contact.R y / (Contact.Q y * Contact.K y * Chart.m)) with hp | hn
  · have ht := strict_tangent hy.1 hy.2 hx.1 hx.2 hxy.ne
    linarith only [ht, hl, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy.le) hp]
  · have ht := strict_tangent hy.1 hy.2 hz.1 hz.2 hyz.ne'
    linarith only [ht, hr, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz.le) hn]

structure Contacts (v a b : ℝ) : Prop where
  a_pos : 0 < a
  a_lt : a < Contact.xi
  b_gt : Contact.xi < b
  b_lt : b < 1/100
  left : Contact.height a = Chord.energy Chart.T v
  right : Contact.height b = Chord.energy Chart.T v

variable {v a b x : ℝ}

theorem Contacts.ab (h : Contacts v a b) : a < b := h.a_lt.trans h.b_gt

theorem Contacts.range (h : Contacts v a b) (hx : x ∈ Icc a b) :
    x ∈ Icc (0:ℝ) (1/100) := ⟨h.a_pos.le.trans hx.1, hx.2.trans h.b_lt.le⟩

theorem Contacts.pos (h : Contacts v a b) (hx : x ∈ Icc a b) :
    0 < Contact.Q x ∧ 0 < Contact.K x := admissible (h.range hx).1 (h.range hx).2

theorem Contacts.above (h : Contacts v a b) (hx : x ∈ Ioo a b) :
    Chord.energy Chart.T v < Contact.height x :=
  height_between hx.1 hx.2 (h.pos ⟨le_rfl,h.ab.le⟩) (h.pos (Ioo_subset_Icc_self hx))
    (h.pos ⟨h.ab.le,le_rfl⟩) h.left.ge h.right.ge

theorem Contacts.inside (h : Contacts v a b)
    (hx : 0 < Contact.Q x ∧ 0 < Contact.K x) (hf : Chord.energy Chart.T v ≤ Contact.height x) :
    x ∈ Icc a b := by
  have ha := h.pos ⟨le_rfl, h.ab.le⟩
  have hb := h.pos ⟨h.ab.le, le_rfl⟩
  constructor
  · by_contra! hxa
    exact h.left.not_gt (height_between hxa h.ab hx ha hb hf h.right.ge)
  · by_contra! hbx
    exact h.right.not_gt (height_between h.ab hbx ha hb hx h.left.ge hf)

theorem Contacts.roots (h : Contacts v a b) (hx : 0 < Contact.Q x ∧ 0 < Contact.K x) :
    Contact.height x = Chord.energy Chart.T v ↔ x = a ∨ x = b := by
  constructor
  · intro he
    obtain ⟨hl,hr⟩ := h.inside hx he.ge
    rcases hl.eq_or_lt with h1|h1
    · exact Or.inl h1.symm
    rcases hr.eq_or_lt with h2|h2
    · exact Or.inr h2
    exact (he.not_gt (h.above ⟨h1,h2⟩)).elim
  · rintro (rfl|rfl)
    · exact h.left
    · exact h.right

theorem Contacts.unique (h : Contacts v a b) {a' b' : ℝ} (h' : Contacts v a' b') :
    a = a' ∧ b = b' := by
  have ha := (h'.roots (h.pos ⟨le_rfl,h.ab.le⟩)).mp h.left
  have hb := (h'.roots (h.pos ⟨h.ab.le,le_rfl⟩)).mp h.right
  exact ⟨ha.resolve_right (h.a_lt.trans h'.b_gt).ne,
    hb.resolve_left (h'.a_lt.trans h.b_gt).ne'⟩

theorem contacts_exist (hv : 0 < v) (hv' : v ≤ 3/1000) :
    ∃ a b, Contacts v a b := by
  have hl : 0 < Contact.xi := (by norm_num : (0:ℝ)<3/1000).trans xi_range.1
  have hr : Contact.xi < 1/100 := xi_range.2.trans (by norm_num)
  have hb : 1 ≤ 1/Contact.Q Contact.xi + Contact.a / (Contact.K Contact.xi * Chart.m) := by
    have hq : Contact.Q Contact.xi ≤ 1 := by
      rw [Contact.Q, Chart.Q_formula]
      nlinarith only [sq_nonneg Contact.xi, sq_nonneg (Data.d:ℝ)]
    have hq' : 1 ≤ 1/Contact.Q Contact.xi := (le_div_iff₀ Contact.xi_Q).2 (by simpa using hq)
    exact hq'.trans (le_add_of_nonneg_right
      (div_nonneg Contact.a_pos.le (mul_nonneg Contact.xi_K.le Chart.m_pos.le)))
  have low (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/100)) (hfar : v^2 < (y-Contact.xi)^2) :
      Contact.height y < Chord.energy Chart.T v := by
    obtain ⟨hq,hk⟩ := admissible hy.1 hy.2
    have hm := Contact.majorant Contact.xi_Q Contact.xi_K Contact.xi_stationary hq hk
    rw [Contact.xi_height] at hm
    unfold Chord.energy
    linarith only [hm, hfar, mul_le_mul_of_nonneg_left hb (sq_nonneg (y-Contact.xi))]
  have h0 := low 0 (by norm_num) (by nlinarith only [xi_range.1,hv,hv'])
  have h1 := low (1/100) (by norm_num) (by nlinarith only [xi_range.2,hv,hv'])
  have hxi : Chord.energy Chart.T v < Contact.height Contact.xi := by
    rw [Chord.energy, Contact.xi_height]
    exact sub_lt_self _ (sq_pos_of_pos hv)
  have hc : ContinuousOn Contact.height (Icc (0:ℝ) (1/100)) := by
    intro y hy
    obtain ⟨hq,hk⟩ := admissible hy.1 hy.2
    exact (wall_height_deriv hq.ne' hk.ne').continuousAt.continuousWithinAt
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Ioo hl.le
    (hc.mono (Icc_subset_Icc le_rfl hr.le)) ⟨h0,hxi⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Ioo' hr.le
    (hc.mono (Icc_subset_Icc hl.le le_rfl)) ⟨h1,hxi⟩
  exact ⟨a,b,ha.1,ha.2,hb.1,hb.2,ha',hb'⟩

/-! ## Construct the arc at the height of the contacts -/

def arcK (v x : ℝ) :=
  Real.exp (Chart.m * (Chord.energy Chart.T v - Real.log (Contact.Q x)))

def usq (v x : ℝ) := (Data.q * (1-Contact.Q x) - 1 + arcK v x) / delta
def wsq (v x : ℝ) := (1 - Data.p * (1-Contact.Q x) - arcK v x) / delta
def arcU (v x : ℝ) := Real.sqrt (usq v x)
def arcW (v x : ℝ) := -Real.sqrt (wsq v x)

private theorem contact_squares (hk : 0 < Contact.K x)
    (he : Contact.height x = Chord.energy Chart.T v) :
    usq v x = (wallU x)^2 ∧ wsq v x = (wallW x)^2 := by
  have hm := Chart.m_pos.ne'
  have e : arcK v x = Contact.K x := by
    rw [arcK, ← he, Contact.height, add_sub_cancel_left, mul_div_cancel₀ _ hm, Real.exp_log hk]
  unfold usq wsq
  rw [e]
  constructor <;> apply (div_eq_iff delta_pos.ne').mpr <;>
    simp only [Contact.Q, Contact.K, Chart.Q, Chart.K, Aux.Q, Aux.K, wallU, wallW, delta] <;> ring

theorem Contacts.matches (h : Contacts v a b) (hx : x ∈ Icc a b)
    (he : Contact.height x = Chord.energy Chart.T v) :
    arcU v x = wallU x ∧ arcW v x = wallW x := by
  obtain ⟨u,w⟩ := contact_squares (h.pos hx).2 he
  obtain ⟨hu,hw⟩ := wall_signs (h.range hx)
  rw [arcU, arcW, u, w, Real.sqrt_sq hu.le, Real.sqrt_sq_eq_abs, abs_of_neg hw, neg_neg]
  exact ⟨rfl,rfl⟩

private theorem pq_pos : (0:ℝ) < Data.p ∧ (0:ℝ) < Data.q :=
  ⟨lt_trans (by norm_num) Chart.p_bounds.1, lt_trans (by norm_num) Chart.q_bounds.1⟩

theorem Contacts.monotone_squares (h : Contacts v a b) :
    StrictMonoOn (usq v) (Icc a b) ∧ StrictAntiOn (wsq v) (Icc a b) := by
  have hq : StrictAntiOn Contact.Q (Icc a b) := by
    intro x hx y hy hxy
    have hl := h.a_pos.trans_le hx.1
    simp only [Contact.Q, Chart.Q_formula]
    nlinarith only [hl,hxy]
  have hk : StrictMonoOn (arcK v) (Icc a b) := by
    intro x hx y hy hxy
    apply Real.exp_lt_exp.mpr
    apply mul_lt_mul_of_pos_left _ Chart.m_pos
    exact sub_lt_sub_left (Real.log_lt_log (h.pos hy).1 (hq hx hy hxy)) _
  constructor
  · intro x hx y hy hxy
    apply div_lt_div_of_pos_right _ delta_pos
    linarith only [mul_lt_mul_of_pos_left (hq hx hy hxy) pq_pos.2, hk hx hy hxy]
  · intro x hx y hy hxy
    apply div_lt_div_of_pos_right _ delta_pos
    linarith only [mul_lt_mul_of_pos_left (hq hx hy hxy) pq_pos.1, hk hx hy hxy]

theorem Contacts.squares_pos (h : Contacts v a b) (hx : x ∈ Icc a b) :
    0 < usq v x ∧ 0 < wsq v x := by
  have hl : a ∈ Icc a b := ⟨le_rfl,h.ab.le⟩
  have hr : b ∈ Icc a b := ⟨h.ab.le,le_rfl⟩
  obtain ⟨hu,hw⟩ := h.monotone_squares
  refine ⟨lt_of_lt_of_le ?_ (hu.monotoneOn hl hx hx.1),
    lt_of_lt_of_le ?_ (hw.antitoneOn hx hr hx.2)⟩
  · rw [(contact_squares (h.pos hl).2 h.left).1]
    exact sq_pos_of_pos (wall_signs (h.range hl)).1
  · rw [(contact_squares (h.pos hr).2 h.right).2]
    exact sq_pos_of_ne_zero (wall_signs (h.range hr)).2.ne

theorem Contacts.arc_signs (h : Contacts v a b) (hx : x ∈ Icc a b) :
    0 < arcU v x ∧ arcW v x < 0 :=
  ⟨Real.sqrt_pos.mpr (h.squares_pos hx).1,
    neg_neg_of_pos (Real.sqrt_pos.mpr (h.squares_pos hx).2)⟩

theorem Contacts.arcU_mono (h : Contacts v a b) :
    StrictMonoOn (arcU v) (Icc a b) :=
  fun _ hx _ hy hxy => Real.sqrt_lt_sqrt (h.squares_pos hx).1.le (h.monotone_squares.1 hx hy hxy)

theorem Contacts.arc_smooth (h : Contacts v a b) (hx : x ∈ Icc a b) :
    ContDiffAt ℝ 1 (arcU v) x ∧ ContDiffAt ℝ 1 (arcW v) x := by
  have hq' : ContDiffAt ℝ 1 Contact.Q x := by
    unfold Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hq := (h.pos hx).1.ne'
  have hk : ContDiffAt ℝ 1 (arcK v) x := by
    unfold arcK
    fun_prop (disch := assumption)
  have hd := delta_pos.ne'
  have hu : ContDiffAt ℝ 1 (usq v) x := by
    unfold usq
    fun_prop (disch := assumption)
  have hw : ContDiffAt ℝ 1 (wsq v) x := by
    unfold wsq
    fun_prop (disch := assumption)
  exact ⟨hu.sqrt (h.squares_pos hx).1.ne', (hw.sqrt (h.squares_pos hx).2.ne').neg⟩

theorem Contacts.arc_conics (h : Contacts v a b) (hx : x ∈ Icc a b) :
    Aux.Q (arcU v x) (arcW v x) = Contact.Q x ∧
    Aux.K (arcU v x) (arcW v x) = arcK v x := by
  have hu : (arcU v x)^2 = usq v x := Real.sq_sqrt (h.squares_pos hx).1.le
  have hw : (arcW v x)^2 = wsq v x := by
    rw [arcW, neg_sq, Real.sq_sqrt (h.squares_pos hx).2.le]
  have hd := delta_pos.ne'
  simp only [Aux.Q, Aux.K, hu, hw, usq, wsq]
  constructor <;> field_simp <;> unfold delta <;> ring

theorem Contacts.arc_height (h : Contacts v a b) (hx : x ∈ Icc a b) :
    height (arcU v x) (arcW v x) = Chord.energy Chart.T v := by
  rw [height, (h.arc_conics hx).1, (h.arc_conics hx).2, arcK, Real.log_exp]
  have hm := Chart.m_pos.ne'
  field_simp
  ring

theorem Contacts.arc_pos (h : Contacts v a b) (hx : x ∈ Icc a b) :
    0 < Aux.Q (arcU v x) (arcW v x) ∧ 0 < Aux.K (arcU v x) (arcW v x) := by
  rw [(h.arc_conics hx).1, (h.arc_conics hx).2]
  exact ⟨(h.pos hx).1, Real.exp_pos _⟩

theorem Contacts.integral (h : Contacts v a b) :
    (∫ x in a..b, wallPsi x) + (∫ x in b..a, arcPsi (arcU v) (arcW v) x) =
      ∫ x in a..b, integrand x (offset v x) :=
  chord_integral h.a_pos.le h.ab.le h.b_lt.le
    (fun _ hx => (h.arc_smooth hx).1) (fun _ hx => (h.arc_smooth hx).2)
    (fun _ hx => h.arc_signs hx) (fun _ hx => (h.arc_pos hx).2)
    (fun _ hx => (h.arc_conics hx).1) (fun _ hx => h.arc_height hx)
    (h.matches ⟨le_rfl,h.ab.le⟩ h.left) (h.matches ⟨h.ab.le,le_rfl⟩ h.right)

/-! ## The lower cap in the rotated plane -/

def cut (u w : ℝ) := Aux.L (-(Data.e:ℝ)*u + Data.c*w)

private theorem c_pos : (0:ℝ) < Data.c := lt_trans (by norm_num) Chart.rotation_bounds.1

theorem cut_wall (x : ℝ) : cut (wallU x) (wallW x) = 0 := by
  unfold cut Aux.L wallU wallW Aux.U Aux.W
  linear_combination -(Data.d:ℝ) * Chart.unit_rotation

private def abscissa (u : ℝ) := (u - (Data.e:ℝ)*Data.d) / Data.c

private theorem wall_at (u : ℝ) : wallU (abscissa u) = u := by
  unfold wallU Aux.U abscissa
  rw [mul_div_cancel₀ _ c_pos.ne']
  ring

private theorem wallU_mono : StrictMono wallU := fun _ _ h =>
  sub_lt_sub_right (mul_lt_mul_of_pos_left h c_pos) _

private theorem cut_at (u w : ℝ) : cut u w = Data.c * (w - wallW (abscissa u)) := by
  have ht := cut_wall (abscissa u)
  rw [wall_at] at ht
  unfold cut Aux.L at ht ⊢
  linarith only [ht]

/-- For fixed U the height increases strictly on the W<0 branch. -/
private theorem height_lt {u l r : ℝ} (hl : 0 < Aux.Q u l ∧ 0 < Aux.K u l)
    (hlr : l < r) (hr : r ≤ 0) :
    (0 < Aux.Q u r ∧ 0 < Aux.K u r) ∧ height u l < height u r := by
  have hs : r^2 < l^2 := by nlinarith only [hlr,hr]
  have hq : Aux.Q u l < Aux.Q u r := sub_lt_sub_left hs _
  have hk : Aux.K u l < Aux.K u r := sub_lt_sub_left (mul_lt_mul_of_pos_left hs pq_pos.2) _
  exact ⟨⟨hl.1.trans hq,hl.2.trans hk⟩, add_lt_add (Real.log_lt_log hl.1 hq)
    (div_lt_div_of_pos_right (Real.log_lt_log hl.2 hk) Chart.m_pos)⟩

theorem Contacts.below (h : Contacts v a b) (hx : x ∈ Ioo a b) :
    cut (arcU v x) (arcW v x) < 0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl,h.ab.le⟩
  have hb : b ∈ Icc a b := ⟨h.ab.le,le_rfl⟩
  have hx' := Ioo_subset_Icc_self hx
  let y := abscissa (arcU v x)
  have hu : wallU y = arcU v x := wall_at _
  have hy : y ∈ Ioo a b := by
    constructor <;> apply wallU_mono.lt_iff_lt.mp
    · rw [hu, ← (h.matches ha h.left).1]
      exact h.arcU_mono ha hx' hx.1
    · rw [hu, ← (h.matches hb h.right).1]
      exact h.arcU_mono hx' hb hx.2
  have ht : height (arcU v x) (arcW v x) < height (arcU v x) (wallW y) := by
    rw [h.arc_height hx', ← hu]
    exact h.above hy
  have hl : 0 < Aux.Q (arcU v x) (wallW y) ∧ 0 < Aux.K (arcU v x) (wallW y) := by
    rw [← hu]
    exact h.pos (Ioo_subset_Icc_self hy)
  have hw : arcW v x < wallW y := by
    rcases lt_trichotomy (arcW v x) (wallW y) with h1 | h1 | h1
    · exact h1
    · rw [h1] at ht
      exact (lt_irrefl _ ht).elim
    · exact (ht.not_gt (height_lt hl h1 (h.arc_signs hx').2.le).2).elim
  rw [cut_at]
  exact mul_neg_of_pos_of_neg c_pos (sub_neg.mpr hw)

private theorem Contacts.level_small (h : Contacts v a b) {u w : ℝ}
    (hp : 0 < Aux.Q u w ∧ 0 < Aux.K u w) (hf : height u w = Chord.energy Chart.T v) :
    u < 1/2 := by
  obtain ⟨hq,hk⟩ := wall_bounds h.a_pos.le (h.ab.trans h.b_lt).le
  have ha := h.pos ⟨le_rfl,h.ab.le⟩
  have h1 : 1/Contact.Q a < 6/5 := (div_lt_iff₀ ha.1).2 (by linarith only [hq])
  have h2 : 1/Contact.K a < 21 := (div_lt_iff₀ ha.2).2 (by linarith only [hk])
  rw [one_div] at h1 h2
  have h3 : -(1/5) < Real.log (Contact.Q a) :=
    by linarith only [h1, Real.one_sub_inv_le_log_of_pos ha.1]
  have h4 : -(1/20) < Real.log (Contact.K a) / Chart.m := by
    apply (lt_div_iff₀ Chart.m_pos).2
    linarith only [h2, Real.one_sub_inv_le_log_of_pos ha.2, Chart.m_bounds.1]
  have hh : -(1/4) < height u w := by
    rw [hf, ← h.left, Contact.height]
    linarith only [h3,h4]
  have hu : Aux.K u w ≤ 1 := by
    unfold Aux.K
    linarith only [mul_nonneg pq_pos.1.le (sq_nonneg u), mul_nonneg pq_pos.2.le (sq_nonneg w)]
  have ht := Real.log_le_sub_one_of_pos hp.1
  have hn := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.2.le hu) Chart.m_pos.le
  unfold height at hh
  have hs : 3/4 < Aux.Q u w := by linarith only [hh, ht, hn]
  unfold Aux.Q at hs
  nlinarith only [hs, sq_nonneg w]

/-- Every point of the central level in the closed lower half-plane
occurs exactly once on the matched-Q arc. -/
theorem Contacts.covers (h : Contacts v a b) {u w : ℝ}
    (hp : 0 < Aux.Q u w ∧ 0 < Aux.K u w) (hf : height u w = Chord.energy Chart.T v)
    (hc : cut u w ≤ 0) :
    ∃! y, y ∈ Icc a b ∧ arcU v y = u ∧ arcW v y = w := by
  let x := abscissa u
  have hu : wallU x = u := wall_at u
  have hw : wallW x < 0 := by
    have ht := cut_wall x
    rw [hu] at ht
    unfold cut Aux.L at ht
    have he : (0:ℝ) < Data.e := lt_trans (by norm_num) Chart.rotation_bounds.2.2.1
    have hs := mul_lt_mul_of_pos_left (h.level_small hp hf) he
    apply neg_of_mul_neg_right _ c_pos.le
    linarith only [ht,hs,Chart.rotation_bounds.2.2.2,Chart.d_bounds.1]
  have hw' : w ≤ wallW x := by
    rw [cut_at] at hc
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hc c_pos)
  have hx : x ∈ Icc a b := by
    have he : (0 < Aux.Q u (wallW x) ∧ 0 < Aux.K u (wallW x)) ∧
        Chord.energy Chart.T v ≤ height u (wallW x) := by
      rcases hw'.eq_or_lt with he | he
      · rw [← he]
        exact ⟨hp,hf.ge⟩
      · obtain ⟨ha,hb⟩ := height_lt hp he hw.le
        exact ⟨ha, hf ▸ hb.le⟩
    rw [← hu] at he
    exact h.inside he.1 he.2
  have he : u ∈ Icc (arcU v a) (arcU v b) := by
    rw [(h.matches ⟨le_rfl,h.ab.le⟩ h.left).1,
        (h.matches ⟨h.ab.le,le_rfl⟩ h.right).1, ← hu]
    exact ⟨wallU_mono.monotone hx.1,wallU_mono.monotone hx.2⟩
  have hcont : ContinuousOn (arcU v) (Icc a b) :=
    fun _ hy => (h.arc_smooth hy).1.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hyu⟩ := intermediate_value_Icc h.ab.le hcont he
  have hp' := h.arc_pos hy
  have hf' := h.arc_height hy
  rw [hyu] at hp' hf'
  have hyw : arcW v y = w := by
    rcases lt_trichotomy (arcW v y) w with h1|h1|h1
    · exact ((height_lt hp' h1 (hw'.trans hw.le)).2.ne (hf'.trans hf.symm)).elim
    · exact h1
    · exact ((height_lt hp h1 (h.arc_signs hy).2.le).2.ne (hf.trans hf'.symm)).elim
  refine ⟨y, ⟨hy,hyu,hyw⟩, ?_⟩
  rintro z ⟨hz,hzu,_⟩
  exact h.arcU_mono.injOn hz hy (hzu.trans hyu.symm)

/-! ## The z-coordinate integral of chords.tex -/

def zK (v z : ℝ) := Real.exp (Chart.m * (Chord.energy Chart.T v - Real.log z))
def zU (v z : ℝ) := Real.sqrt ((Data.q*(1-z) - 1 + zK v z) / delta)
def zW (v z : ℝ) := -Real.sqrt ((1-Data.p*(1-z) - zK v z) / delta)

theorem zK_formula (v z : ℝ) (hz : 0 < z) :
    zK v z = Contact.K Contact.xi * Real.exp (-Chart.m*v^2) *
      (Contact.Q Contact.xi / z)^Chart.m := by
  rw [Real.rpow_def_of_pos (div_pos Contact.xi_Q hz),
    Real.log_div Contact.xi_Q.ne' hz.ne', ← Real.exp_log Contact.xi_K,
    ← Real.exp_add, ← Real.exp_add, zK, Chord.energy, ← Contact.xi_height, Contact.height]
  congr 1
  have hm := Chart.m_pos.ne'
  field_simp
  ring

theorem Contacts.z_smooth (h : Contacts v a b) (hx : x ∈ Icc a b) :
    ContDiffAt ℝ 1 (zU v) (Contact.Q x) ∧ ContDiffAt ℝ 1 (zW v) (Contact.Q x) := by
  have hz := (h.pos hx).1.ne'
  have hd := delta_pos.ne'
  have hu := (h.squares_pos hx).1.ne'
  have hw := (h.squares_pos hx).2.ne'
  unfold zU zW zK
  constructor <;> fun_prop (disch := assumption)

theorem Contacts.arc_pullback (h : Contacts v a b) (hx : x ∈ Icc a b) :
    arcPsi (arcU v) (arcW v) x = arcPsi (zU v) (zW v) (Contact.Q x) * (-2*x) := by
  obtain ⟨u,w⟩ := h.z_smooth hx
  have hu : deriv (arcU v) x = deriv (zU v) (Contact.Q x) * (-2*x) :=
    (u.differentiableAt_one.hasDerivAt.comp x (wall_Q_deriv x)).deriv
  have hw : deriv (arcW v) x = deriv (zW v) (Contact.Q x) * (-2*x) :=
    (w.differentiableAt_one.hasDerivAt.comp x (wall_Q_deriv x)).deriv
  unfold arcPsi
  rw [hu, hw, show zU v (Contact.Q x) = arcU v x from rfl,
    show zW v (Contact.Q x) = arcW v x from rfl]
  unfold Aux.omega Aux.dQ Aux.dK
  ring

def contour (v a b : ℝ) :=
  (∫ x in a..b, wallPsi x) + (∫ z in Contact.Q b..Contact.Q a, arcPsi (zU v) (zW v) z)

theorem Contacts.contour_eq (h : Contacts v a b) :
    contour v a b = ∫ x in a..b, integrand x (offset v x) := by
  have he : uIcc b a = Icc a b := uIcc_of_ge h.ab.le
  have hc : ContinuousOn (arcPsi (zU v) (zW v)) (Contact.Q '' uIcc b a) := by
    rw [he]
    rintro _ ⟨x,hx,rfl⟩
    exact (arc_cont (h.z_smooth hx).1 (h.z_smooth hx).2
      (h.arc_pos hx).1.ne' (h.arc_pos hx).2.ne').continuousWithinAt
  have hs : (∫ x in b..a, arcPsi (zU v) (zW v) (Contact.Q x) * (-2*x)) =
      ∫ z in Contact.Q b..Contact.Q a, arcPsi (zU v) (zW v) z :=
    intervalIntegral.integral_comp_mul_deriv' (fun x _ => wall_Q_deriv x)
      (by fun_prop) hc
  have ha : (∫ x in b..a, arcPsi (arcU v) (arcW v) x) =
      ∫ x in b..a, arcPsi (zU v) (zW v) (Contact.Q x) * (-2*x) :=
    intervalIntegral.integral_congr (fun _ hx => h.arc_pullback (he ▸ hx))
  unfold contour
  rw [← hs, ← ha]
  exact h.integral

/-- The locally defined real contour is extended by oddness on negative
arguments and by zero outside the real interval of short chords. -/
def chord (v : ℝ) :=
  if hv : 0 < |v| ∧ |v| ≤ 3/1000 then
    let h := contacts_exist hv.1 hv.2
    let c := contour |v| h.choose h.choose_spec.choose
    if v < 0 then -c else c
  else 0

theorem chord_zero : chord 0 = 0 := by simp [chord]

theorem chord_neg (v : ℝ) : chord (-v) = -chord v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp only [chord, abs_neg, if_pos hv, if_neg (neg_pos.mpr hv).not_gt]
    split <;> simp
  · simp [chord_zero]
  · simp only [chord, abs_neg, if_neg hv.not_gt, if_pos (neg_neg_of_pos hv)]
    split <;> simp

theorem chord_eq_contour (hv : 0 < v) (hv' : v ≤ 3/1000) (h : Contacts v a b) :
    chord v = contour v a b := by
  let ht := contacts_exist hv hv'
  obtain ⟨hl,hr⟩ := h.unique ht.choose_spec.choose_spec
  simp only [chord, abs_of_pos hv, dif_pos (And.intro hv hv'), if_neg hv.not_gt]
  rw [hl, hr]

theorem chord_reduced (hv : 0 < v) (hv' : v ≤ 3/1000) (h : Contacts v a b) :
    chord v = ∫ x in a..b, integrand x (offset v x) :=
  (chord_eq_contour hv hv' h).trans h.contour_eq


end
end Dyadic.ChordForm
