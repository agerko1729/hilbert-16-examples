import Quartic75.FieldAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational coefficients of the 77-cycle family

The homogeneous arithmetic and the leading coefficient extraction come from
the 75-cycle proof. The record stores raw ordinary controls, as in the orbit
equation. The parameter w0 is the tangent of half the rotation angle.
-/
namespace Quartic77

structure Params where
  w0 : ℚ
  p : ℚ
  q : ℚ
  d : ℚ
  m : ℚ
  eps : ℚ
  a0 : ℚ
  a1 : ℚ
  a2 : ℚ
  a3 : ℚ
  a4 : ℚ
  a5 : ℚ
  g : ℚ
  t0 : ℚ
  t1 : ℚ
  t3 : ℚ
  t5 : ℚ
  y1 : ℚ
  y2 : ℚ
  y3 : ℚ
  y4 : ℚ
  y5 : ℚ
  y6 : ℚ
  gamma : ℚ

namespace Params
variable (cfg : Params)

def c : ℚ := (1-cfg.w0^2)/(1+cfg.w0^2)
def e : ℚ := 2*cfg.w0/(1+cfg.w0^2)
def nu : ℚ := 1/cfg.m

theorem unit_rotation : cfg.c^2 + cfg.e^2 = 1 := by
  unfold c e
  field_simp
  ring

theorem c_size : |cfg.c| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [cfg.unit_rotation, sq_nonneg cfg.e]

theorem e_size : |cfg.e| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [cfg.unit_rotation, sq_nonneg cfg.c]

/-- Axial level and pressure of section 4.3 of the coefficient prescription. -/
def axisT (k : ℚ) : ℚ := cfg.m*(1-1/k)/(cfg.m+1)
def axisE (k a b f : ℚ) : ℚ :=
  (cfg.m-1)*a + cfg.m*b*cfg.axisT k + (cfg.m+3/2)*f*(cfg.axisT k)^2

def axisC1 (k f : ℚ) : ℚ := (cfg.m+3/2)*f/(k*(cfg.m+1))
def axisC0 (k b f : ℚ) : ℚ := cfg.m*b/(k*(cfg.m+1)) + cfg.axisC1 k f * cfg.axisT k

def EU : ℚ := cfg.axisE cfg.p cfg.a0 cfg.a1 cfg.a2
def EW : ℚ := cfg.axisE cfg.q cfg.a3 cfg.a4 cfg.a5
def U0 : ℚ := cfg.axisC0 cfg.p cfg.a1 cfg.a2
def U1 : ℚ := cfg.axisC1 cfg.p cfg.a2
def W0 : ℚ := cfg.axisC0 cfg.q cfg.a4 cfg.a5
def W1 : ℚ := cfg.axisC1 cfg.q cfg.a5

/-- Convert the rounded, normalized input to the raw controls of the orbit equation. -/
def toRaw : Params :=
  let u := (cfg.m-1)*cfg.y5/cfg.EU
  let w := (cfg.m-1)*cfg.y6/cfg.EW
  { cfg with
    y2 := cfg.y2 + u*(cfg.U1/2+(cfg.m/2)*cfg.U0/(cfg.m-1))
                 + w*(cfg.W1/2+(cfg.m/2-1)*cfg.W0/(cfg.m-1))
    y3 := cfg.y3 - u*cfg.U1/2 - w*cfg.W1/2
    y4 := cfg.y4 - u*cfg.U0/(cfg.m-1) + w*cfg.W0/(cfg.m-1)
    y5 := u
    y6 := w }

/-- This is the polynomial divided difference used to reduce each translation column. -/
theorem axis_diff (k a b f z : ℚ) (hk : k ≠ 0) (hm : cfg.m+1 ≠ 0) :
    (cfg.m-1)*a + cfg.m*b*z + (cfg.m+3/2)*f*z^2 - cfg.axisE k a b f =
      k*(cfg.m+1)*(z-cfg.axisT k)*(cfg.axisC0 k b f+cfg.axisC1 k f*z) := by
  simp only [axisE, axisC0, axisC1]
  field_simp
  ring

/-- Raw columns related by the two specified translations give the normalized sum. -/
theorem conversion (hU : cfg.EU ≠ 0) (hW : cfg.EW ≠ 0) (hm : cfg.m-1 ≠ 0)
    (F₁ F₂ F₃ F₄ F₅ F₆ : ℝ) :
    let T₁ := (cfg.U1:ℝ)/2*(F₂-F₃) + (cfg.m:ℝ)*cfg.U0/(2*(cfg.m-1))*F₂
                - (cfg.U0:ℝ)/(cfg.m-1)*F₄
    let T₂ := (cfg.W1:ℝ)/2*(F₂-F₃) + (cfg.m:ℝ)*cfg.W0/(2*(cfg.m-1))*F₂
                - (cfg.W0:ℝ)/(cfg.m-1)*(F₂-F₄)
    let y := cfg.toRaw
    y.y1*F₁ + y.y2*F₂ + y.y3*F₃ + y.y4*F₄
      + y.y5*((cfg.EU:ℝ)/(cfg.m-1)*F₅ - T₁)
      + y.y6*((cfg.EW:ℝ)/(cfg.m-1)*F₆ - T₂) =
      cfg.y1*F₁ + cfg.y2*F₂ + cfg.y3*F₃ + cfg.y4*F₄ + cfg.y5*F₅ + cfg.y6*F₆ := by
  have hu : (cfg.EU:ℝ) ≠ 0 := by exact_mod_cast hU
  have hw : (cfg.EW:ℝ) ≠ 0 := by exact_mod_cast hW
  have ht : (cfg.m:ℝ)-1 ≠ 0 := by exact_mod_cast hm
  simp only [toRaw]
  push_cast
  field_simp
  ring

theorem axisT_range (k : ℚ) (hk : 1 < k) (hm : 0 < cfg.m) :
    0 < cfg.axisT k ∧ cfg.axisT k < 1 := by
  have hk' : 0 < k := lt_trans zero_lt_one hk
  have hk₁ : 1/k < 1 := by rw [div_lt_iff₀ hk']; simpa using hk
  have hk₂ : 0 < 1/k := one_div_pos.mpr hk'
  have hm' : 0 < cfg.m+1 := by linarith
  unfold axisT
  refine ⟨div_pos (mul_pos hm (sub_pos.mpr hk₁)) hm', (div_lt_iff₀ hm').mpr ?_⟩
  nlinarith only [mul_pos hm hk₂]

theorem EU_lower (hp : 1 < cfg.p) (hm : 2700 ≤ cfg.m) (h₀ : 2/5 ≤ cfg.a0)
    (h₁ : 0 ≤ cfg.a1) (h₂ : 0 ≤ cfg.a2) : 1000 < cfg.EU := by
  have hm' : 0 < cfg.m := by linarith
  have hp' := (cfg.axisT_range cfg.p hp hm').1
  have h : 0 ≤ cfg.m*cfg.a1*cfg.axisT cfg.p + (cfg.m+3/2)*cfg.a2*(cfg.axisT cfg.p)^2 := by
    positivity
  unfold EU axisE
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₀), hm, h₀]

/-- The W-axis pressure is small. Use its whole quadratic, which is decreasing
on the indicated axial-level interval, to allow a fairly wide range of q. -/
theorem EW_upper (hm : cfg.m = 2789) (hq : 104915/10000 ≤ cfg.q) (hq' : cfg.q ≤ 104916/10000)
    (ha : cfg.a3 ≤ 113227642/10^10) (hb : cfg.a4 ≤ -249592186/10^10)
    (hc : cfg.a5 ≤ 137520653/10^10) : cfg.EW < -13/10^6 := by
  have hq₀ : 0 < cfg.q := by linarith
  have hq₁ : 1/cfg.q ≤ 10000/104915 := (div_le_iff₀ hq₀).mpr (by linarith)
  have hq₂ : 10000/104916 ≤ 1/cfg.q := (le_div_iff₀ hq₀).mpr (by linarith)
  let t := cfg.axisT cfg.q
  have ht : 904359/10^6 ≤ t ∧ t ≤ 904363/10^6 := by
    dsimp only [t, axisT]
    rw [hm]
    constructor <;> linarith only [hq₁, hq₂]
  have ht₀ : 0 ≤ t := by linarith only [ht.1]
  have hb' := mul_le_mul_of_nonneg_right hb ht₀
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  change (cfg.m-1)*cfg.a3 + cfg.m*cfg.a4*t + (cfg.m+3/2)*cfg.a5*t^2 < _
  rw [hm]
  have hj := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  linarith only [ha, hb', hc', ht.1, hj]

end Params

/-- Coarse, rational hypotheses sufficient to keep the X⁴ term in each component. -/
structure DegreeBounds (cfg : Params) : Prop where
  p_lower : 1 < cfg.p
  pq : cfg.p ≤ cfg.q
  m_pos : 0 < cfg.m
  eps_pos : 0 < cfg.eps
  gamma_pos : 0 < cfg.gamma
  gamma_upper : cfg.gamma ≤ 1
  d_pos : 0 < cfg.d
  d_upper : cfg.d ≤ 1/2
  a2_size : |cfg.a2| ≤ 1
  a5_size : |cfg.a5| ≤ 1
  t5_neg : cfg.t5 < 0

theorem DegreeBounds.toRaw {cfg : Params} (h : DegreeBounds cfg) : DegreeBounds cfg.toRaw :=
  ⟨h.p_lower, h.pq, h.m_pos, h.eps_pos, h.gamma_pos, h.gamma_upper, h.d_pos, h.d_upper,
   h.a2_size, h.a5_size, h.t5_neg⟩

/-- Bounds on the normalized data used to bound the raw controls. -/
structure ControlBounds (cfg : Params) : Prop where
  m_eq : cfg.m = 2789
  p_lower : 1 < cfg.p
  q_lower : 104915/10000 ≤ cfg.q
  q_upper : cfg.q ≤ 104916/10000
  a0_lower : 2/5 ≤ cfg.a0
  a1_lower : 0 ≤ cfg.a1
  a1_upper : cfg.a1 ≤ 5
  a2_eq : cfg.a2 = 1
  a3_upper : cfg.a3 ≤ 113227642/10^10
  a4_lower : -1/10 ≤ cfg.a4
  a4_upper : cfg.a4 ≤ -249592186/10^10
  a5_lower : 0 ≤ cfg.a5
  a5_upper : cfg.a5 ≤ 137520653/10^10
  y1_size : |cfg.y1| ≤ 1
  y2_size : |cfg.y2| ≤ 3
  y3_size : |cfg.y3| ≤ 1
  y4_size : |cfg.y4| ≤ 4
  y5_size : |cfg.y5| ≤ 1/5
  y6_size : |cfg.y6| ≤ 2/10^7

namespace ControlBounds
variable {cfg : Params} (h : ControlBounds cfg)

include h

theorem EU : 1000 < cfg.EU :=
  cfg.EU_lower h.p_lower (by linarith only [h.m_eq]) h.a0_lower h.a1_lower
    (by rw [h.a2_eq]; norm_num)

theorem EW : cfg.EW < -13/10^6 :=
  cfg.EW_upper h.m_eq h.q_lower h.q_upper h.a3_upper h.a4_upper h.a5_upper

theorem shiftU : |cfg.toRaw.y5| ≤ 1 := by
  have hE : 0 < cfg.EU := by linarith only [h.EU]
  change |(cfg.m-1)*cfg.y5/cfg.EU| ≤ 1
  rw [h.m_eq, abs_div, abs_mul, abs_of_pos hE, div_le_iff₀ hE]
  norm_num
  linarith only [h.y5_size, h.EU]

theorem shiftW : |cfg.toRaw.y6| ≤ 50 := by
  have hE : cfg.EW < 0 := by linarith only [h.EW]
  change |(cfg.m-1)*cfg.y6/cfg.EW| ≤ 50
  rw [h.m_eq, abs_div, abs_mul, abs_of_neg hE, div_le_iff₀ (neg_pos.mpr hE)]
  norm_num
  linarith only [h.y6_size, h.EW]

private theorem column_sizes :
    |cfg.U0| ≤ 7 ∧ |cfg.U1| ≤ 2 ∧ |cfg.W0| ≤ 1/50 ∧ |cfg.W1| ≤ 1/100 := by
  have hm : 0 < cfg.m := by linarith only [h.m_eq]
  have hq : 10 < cfg.q := by linarith only [h.q_lower]
  have hp : 0 < cfg.p := by linarith only [h.p_lower]
  have hu : 0 < cfg.p*(2789+1) := by positivity
  have hw : 0 < cfg.q*(2789+1) := by positivity
  have a₄ : |cfg.a4| ≤ 1/10 := by
    rw [abs_le]
    constructor <;> linarith only [h.a4_lower,h.a4_upper]
  have hu₁ : |cfg.U1| ≤ 2 := by
    rw [Params.U1, Params.axisC1, h.m_eq, h.a2_eq, abs_div, abs_of_pos hu, div_le_iff₀ hu]
    norm_num
    linarith only [h.p_lower]
  have hw₁ : |cfg.W1| ≤ 1/100 := by
    rw [Params.W1, Params.axisC1, h.m_eq, abs_div, abs_mul, abs_of_nonneg h.a5_lower,
      abs_of_pos hw, div_le_iff₀ hw]
    norm_num
    linarith only [h.a5_upper, hq]
  refine ⟨?_, hu₁, ?_, hw₁⟩
  · have ht := cfg.axisT_range cfg.p h.p_lower hm
    have hh : |cfg.m*cfg.a1/(cfg.p*(cfg.m+1))| ≤ 5 := by
      rw [h.m_eq, abs_div, abs_mul, abs_of_nonneg h.a1_lower, abs_of_pos hu, div_le_iff₀ hu]
      norm_num
      linarith only [h.a1_upper, h.p_lower]
    apply (abs_add_le (cfg.m*cfg.a1/(cfg.p*(cfg.m+1))) (cfg.U1 * cfg.axisT cfg.p)).trans
    rw [abs_mul, abs_of_pos ht.1]
    linarith only [hh, mul_le_mul_of_nonneg_right hu₁ ht.1.le, ht.2]
  · have ht := cfg.axisT_range cfg.q (by linarith only [hq]) hm
    have hh : |cfg.m*cfg.a4/(cfg.q*(cfg.m+1))| ≤ 1/100 := by
      rw [h.m_eq, abs_div, abs_mul, abs_of_pos hw, div_le_iff₀ hw]
      norm_num
      linarith only [a₄, hq]
    apply (abs_add_le (cfg.m*cfg.a4/(cfg.q*(cfg.m+1))) (cfg.W1 * cfg.axisT cfg.q)).trans
    rw [abs_mul, abs_of_pos ht.1]
    linarith only [hh, mul_le_mul_of_nonneg_right hw₁ ht.1.le, ht.2]

theorem raw_sizes :
    |cfg.toRaw.y1| ≤ 1 ∧ |cfg.toRaw.y2| ≤ 9 ∧ |cfg.toRaw.y3| ≤ 3 ∧
      |cfg.toRaw.y4| ≤ 5 ∧ |cfg.toRaw.y5| ≤ 1 ∧ |cfg.toRaw.y6| ≤ 50 := by
  obtain ⟨hu₀, hu₁, hw₀, hw₁⟩ := h.column_sizes
  let u := cfg.toRaw.y5
  let w := cfg.toRaw.y6
  have hu : |u| ≤ 1 := h.shiftU
  have hw : |w| ≤ 50 := h.shiftW
  have h₀ := mul_le_mul hu hu₀ (abs_nonneg _) zero_le_one
  have h₁ := mul_le_mul hu hu₁ (abs_nonneg _) zero_le_one
  have g₀ := mul_le_mul hw hw₀ (abs_nonneg _) (by norm_num)
  have g₁ := mul_le_mul hw hw₁ (abs_nonneg _) (by norm_num)
  simp only [← abs_mul, abs_le] at h₀ h₁ g₀ g₁
  refine ⟨h.y1_size, ?_, ?_, ?_, hu, hw⟩
  · change |cfg.y2 + u*(cfg.U1/2+cfg.m/2*cfg.U0/(cfg.m-1))
                   + w*(cfg.W1/2+(cfg.m/2-1)*cfg.W0/(cfg.m-1))| ≤ 9
    rw [h.m_eq, abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,g₀.1,g₀.2,g₁.1,g₁.2,
      (abs_le.mp h.y2_size).1, (abs_le.mp h.y2_size).2]
  · change |cfg.y3 - u*cfg.U1/2 - w*cfg.W1/2| ≤ 3
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,g₁.1,g₁.2,
      (abs_le.mp h.y3_size).1, (abs_le.mp h.y3_size).2]
  · change |cfg.y4 - u*cfg.U0/(cfg.m-1) + w*cfg.W0/(cfg.m-1)| ≤ 5
    rw [h.m_eq, abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,g₀.1,g₀.2,
      (abs_le.mp h.y4_size).1, (abs_le.mp h.y4_size).2]

end ControlBounds

end Quartic77
