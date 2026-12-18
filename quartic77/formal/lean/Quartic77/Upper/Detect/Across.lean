import Quartic77.Upper.Detect.Route

/-! The W primitive extends across the saddle axes along any lifted orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open Peak77.Nominal (kAt kAt_pos prim prim_diff wD wAbs wD_cont)
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
variable {F z a b : ℝ}
theorem ray_tangent (hz : 0 < z) (ha : 0 < a) :
    (a-z)*(-m*kAt F z/z) ≤ kAt F a-kAt F z := by
  have hl := log_line ha hz
  have hh := log_line (kAt_pos F a) (kAt_pos F z)
  have hu : Real.log (kAt F a)-Real.log (kAt F z)= -m*(Real.log a-Real.log z) := by
    simp only [kAt,Real.log_exp];ring
  rw [hu] at hh
  rw [←mul_div_assoc,div_le_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left hh hz.le,
    mul_le_mul_of_nonneg_left hl (mul_pos Chart.m_pos (kAt_pos F z)).le]

theorem rad_between (ha : 0 < a) (hab : z ∈ Icc a b) (hl : wrad F a ≤ 0) (hr : wrad F b ≤ 0) :
    wrad F z ≤ 0 := by
  have hz := ha.trans_le hab.1
  have hb := hz.trans_le hab.2
  unfold wrad at hl hr ⊢
  rw [div_le_iff₀ delta_pos,zero_mul] at hl hr ⊢
  rcases le_total 0 (p+(-m*kAt F z/z)) with h|h
  · linarith only [hr,ray_tangent (F:=F) hz hb,mul_nonneg (sub_nonneg.mpr hab.2) h]
  · linarith only [hl,ray_tangent (F:=F) hz ha,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab.1) h]

section
open MeasureTheory
variable {x y : ℝ}
private theorem pos_int {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable f volume x y :=
  ContinuousOn.intervalIntegrable (fun _ hs => (hc ((lt_min hx hy).trans_le hs.1)).continuousWithinAt)

theorem prim_der {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) : HasDerivAt (prim f) (f x) x := by
  have h : ContinuousOn f (Ioi 0) := fun _ hs => (hc hs).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (pos_int hc zero_lt_one hx)
    ⟨Ioi 0,Ioi_mem_nhds hx,h.aestronglyMeasurable measurableSet_Ioi⟩ (hc hx)

end

def anchor (F : ℝ) := Classical.epsilon (fun v => 0 < v ∧ wrad F v ≤ 0)
def WP (F z : ℝ) := prim (wD F) z - prim (wD F) (anchor F)
theorem wzero (hr : wrad F z ≤ 0) : wD F z = 0 := by
  rw [wD,show wAbs F z=Real.sqrt (wrad F z) from rfl,Real.sqrt_eq_zero_of_nonpos hr,mul_zero,zero_div]
theorem wpzero (hz : 0 < z) (hr : wrad F z ≤ 0) : WP F z = 0 := by
  have hu : 0 < anchor F ∧ wrad F (anchor F) ≤ 0 := Classical.epsilon_spec (show ∃ v:ℝ,0<v ∧ wrad F v ≤ 0 from ⟨z,hz,hr⟩)
  rw [WP,←prim_diff (wD_cont F) hu.1 hz]
  have h (t : ℝ) (ht : t ∈ uIcc (anchor F) z) : wD F t = 0 := by
    rcases le_total (anchor F) z with he|he
    · rw [uIcc_of_le he] at ht
      exact wzero (rad_between hu.1 ht hu.2 hr)
    · rw [uIcc_of_ge he] at ht
      exact wzero (rad_between hz ht hr hu.2)
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_zero]

def orient (y : ℝ) : ℝ := if y < 0 then -1 else 1
theorem orient_unit (y : ℝ) : |orient y|=1 := by unfold orient;split_ifs <;> norm_num
theorem orient_abs (y : ℝ) : orient y*|y| = y := by
  unfold orient
  split_ifs with h
  · rw [abs_of_neg h,neg_one_mul,neg_neg]
  · rw [abs_of_nonneg (le_of_not_gt h),one_mul]
theorem sign_abs (j : Bool) : |sign j|=1 := by cases j <;> norm_num [sign]
theorem orient_value {j : Bool} {x : ℝ} (h : 0 < sign j*x) : orient x=sign j := by
  cases j
  · have ht : x<0 := by simpa [sign] using h
    simp only [orient,sign,if_pos ht,Bool.false_eq_true,if_false]
  · have ht : 0<x := by simpa [sign] using h
    simp only [orient,sign,if_neg ht.not_gt,if_true]

theorem orient_same {w : ℝ → ℝ} {t : ℝ} (hw : ContinuousAt w t) (h : w t ≠ 0) :
    ∀ᶠ s in 𝓝 t,orient (w s)=orient (w t) := by
  rcases lt_or_gt_of_ne h with a|a
  · filter_upwards [hw.eventually_lt continuousAt_const a] with u hu
    simp only [orient,if_pos a,if_pos hu]
  · filter_upwards [continuousAt_const.eventually_lt hw a] with u hu
    simp only [orient,if_neg a.not_gt,if_neg hu.not_gt]

variable {Γ : Set Plane} {l : ChartLoop Γ}
def lowerPrimitive (l : ChartLoop Γ) (F t : ℝ) := orient (𝒲 l t)*WP F (𝒬 l t)

theorem Route.w_der (h : Route l F) (t : ℝ) :
    HasDerivAt (lowerPrimitive l F)
      (orient (𝒲 l t)*(wD F (𝒬 l t)*Clear.dq (l.x t) (l.y t) (l.V t).1 (l.V t).2)) t := by
  have hp (s : ℝ) : 0 < 𝒬 l s := (h.point s).posQ
  by_cases ht : 𝒲 l t=0
  · have hn : wrad F (𝒬 l t)<0 := by
      have hu := (radicals (l.x t) (l.y t) F).2
      change wrad F (𝒬 l t)=(𝒲 l t)^2-_ at hu
      rw [hu,ht,zero_pow (by decide),zero_sub,neg_neg_iff_pos]
      exact div_pos (sub_pos.mpr ((h.point t).area.k_low (h.below t))) delta_pos
    have hc : ContinuousAt (fun s => wrad F (𝒬 l s)) t := by
      have hv := (dq l t).continuousAt
      have hq := (hp t).ne'
      unfold wrad kAt
      fun_prop
    have he : lowerPrimitive l F =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [hc.eventually_lt continuousAt_const hn] with s hs
      rw [lowerPrimitive,wpzero (hp s) hs.le,mul_zero]
    rw [wzero hn.le,zero_mul,mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq he
  have hd := (((prim_der (wD_cont F) (hp t)).sub_const
    (prim (wD F) (anchor F))).comp t (dq l t)).const_mul (orient (𝒲 l t))
  apply hd.congr_of_eventuallyEq
  filter_upwards [orient_same (dw l t).continuousAt ht] with s hs
  rw [lowerPrimitive,hs]
  rfl
end Detect

end
end Quartic77.Upper
