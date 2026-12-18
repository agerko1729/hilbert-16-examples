import Quartic77.Upper.Total
import Quartic77.Upper.PolynomialSlices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Total length bound and a continuous majorant for the length inside a small square. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Variation
open MeasureTheory
variable {T a r : ℝ} {f w : ℝ → ℝ}
def mask (a r t : ℝ) := 2/(1+((t-a)/r)^2)
theorem mask_pos (a r t : ℝ) : 0 < mask a r t := by unfold mask;positivity
theorem mask_c (a r : ℝ) : Continuous (mask a r) := by
  unfold mask
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)
theorem mask_one {t : ℝ} (hr : 0 < r) (ht : |t-a| ≤ r) : 1 ≤ mask a r t := by
  have h : |(t-a)/r| ≤ 1 := by rw [abs_div,abs_of_pos hr,div_le_one hr];exact ht
  rw [mask,le_div_iff₀ (by positivity)]
  nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem clipped (few : Loop.few T f w 6) (hw : Continuous w)
    (hd : ∀ t, HasDerivAt f (w t) t) (hT : 0 < T) (a : ℝ) (hr : 0 < r) :
    (∫ t in (0:ℝ)..T, mask a r (f t) * |w t|) ≤ 48*r := by
  let U := fun x : ℝ => 2*r*Real.arctan ((x-a)/r)
  have hi : Injective U := by
    intro x y he
    have h := Real.arctan_injective (mul_left_cancel₀ (by positivity : 2*r ≠ 0) he)
    linarith only [div_left_inj' hr.ne' |>.mp h]
  let W := fun t => mask a r (f t)*w t
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hh : Continuous W := ((mask_c a r).comp hf).mul hw
  have he (t : ℝ) : HasDerivAt (U ∘ f) (W t) t := by
    apply (((((hd t).sub_const a).div_const r).arctan).const_mul (2*r)).congr_deriv
    unfold W mask
    field_simp
  have hl : Loop.few T (U ∘ f) W 6 := by
    intro b S hs
    rcases S.eq_empty_or_nonempty with hs'|⟨t,ht⟩
    · simp [hs']
    apply few (f t) S
    intro i hj
    exact ⟨(hs i hj).1,hi ((hs i hj).2.1.trans (hs t ht).2.1.symm),
      right_ne_zero_of_mul (hs i hj).2.2⟩
  have val (t : ℝ) (_ : t ∈ Icc 0 T) : (U ∘ f) t ∈ Icc (-4*r) (4*r) := by
    let x := (f t-a)/r
    have hp := Real.arctan_lt_pi_div_two x
    have hm := Real.arctan_lt_pi_div_two (-x)
    rw [Real.arctan_neg] at hm
    have h : Real.arctan x ∈ Icc (-2) 2 :=
      ⟨by linarith only [hm,Real.pi_le_four],by linarith only [hp,Real.pi_le_four]⟩
    change -4*r ≤ 2*r*Real.arctan x ∧ 2*r*Real.arctan x ≤ 4*r
    constructor <;> nlinarith only [hr,h.1,h.2]
  have hv := total hl hh he hT val
  simp only [W,abs_mul,abs_of_pos (mask_pos _ _ _),Nat.cast_ofNat] at hv
  linarith only [hv]
end Variation

namespace ChartLoop
open MeasureTheory Variation
variable {Γ : Set Plane} (l : ChartLoop Γ)
def rate (t : ℝ) := |(l.V t).1| + |(l.V t).2|
theorem rate_nn (t : ℝ) : 0 ≤ l.rate t := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem rate_c : Continuous l.rate := l.cont.fst.abs.add l.cont.snd.abs

theorem length : (∫ t in (0:ℝ)..l.T, l.rate t) ≤ 48 := by
  have hx := total l.few_x l.cont.fst (fun t => first_der (l.der t)) l.pos
    (fun t _ => abs_le.mp (l.inside t).left)
  have hy := total l.few_y l.cont.snd (fun t => second_der (l.der t)) l.pos
    (fun t _ => abs_le.mp (l.inside t).right)
  unfold rate
  rw [intervalIntegral.integral_add
    (l.cont.fst.abs.intervalIntegrable _ _) (l.cont.snd.abs.intervalIntegrable _ _)]
  norm_num only [Nat.cast_ofNat] at hx hy
  linarith only [hx,hy]

def box (P : Plane) (r t : ℝ) :=
    mask P.1 r (l.z t).1 * |(l.V t).1| + mask P.2 r (l.z t).2 * |(l.V t).2|
theorem box_nn (P : Plane) (r t : ℝ) : 0 ≤ l.box P r t :=
  add_nonneg (mul_nonneg (mask_pos _ _ _).le (abs_nonneg _)) (mul_nonneg (mask_pos _ _ _).le (abs_nonneg _))
theorem box_c (P : Plane) (r : ℝ) : Continuous (l.box P r) :=
  (((mask_c _ _).comp l.toLoop.continuous.fst).mul l.cont.fst.abs).add
    (((mask_c _ _).comp l.toLoop.continuous.snd).mul l.cont.snd.abs)
theorem box_rate {P : Plane} {r t : ℝ} (hr : 0 < r) (h : dist (l.z t) P ≤ r) :
    l.rate t ≤ l.box P r t := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) (mask_one hr h.1))
    (le_mul_of_one_le_left (abs_nonneg _) (mask_one hr h.2))
theorem box_length (P : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ t in (0:ℝ)..l.T, l.box P r t) ≤ 96*r := by
  have hx := clipped l.few_x l.cont.fst (fun t => first_der (l.der t)) l.pos P.1 hr
  have hy := clipped l.few_y l.cont.snd (fun t => second_der (l.der t)) l.pos P.2 hr
  have h₁ : Continuous (fun t => mask P.1 r (l.z t).1 * |(l.V t).1|) :=
    ((mask_c _ _).comp l.toLoop.continuous.fst).mul l.cont.fst.abs
  have h₂ : Continuous (fun t => mask P.2 r (l.z t).2 * |(l.V t).2|) :=
    ((mask_c _ _).comp l.toLoop.continuous.snd).mul l.cont.snd.abs
  unfold box
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  linarith only [hx,hy]
end ChartLoop

end
end Quartic77.Upper
