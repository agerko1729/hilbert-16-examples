import Quartic77.Upper.Arc
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! A logarithmic weight controls all distances to a contact with one variation estimate. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Clear
open MeasureTheory
def ramp (a x : ℝ) := Real.arsinh ((x-a)/cut)
def dens (a x : ℝ) := 1/(cut*Real.sqrt (1+((x-a)/cut)^2))
theorem dp (a x : ℝ) : 0 < dens a x := by have hh := cut_pos;unfold dens;positivity
theorem dc (a : ℝ) : Continuous (dens a) := by
  have hh := cut_pos
  unfold dens
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)
theorem ramp_der (a x : ℝ) : HasDerivAt (ramp a) (dens a x) x := by
  apply ((Real.hasDerivAt_arsinh _).comp x (((hasDerivAt_id x).sub_const a).div_const cut)).congr_deriv
  simp only [dens,one_div,mul_inv_rev,id_eq]
theorem ramp_inj (a : ℝ) : Injective (ramp a) :=
  (strictMono_of_deriv_pos (fun t => (ramp_der a t).deriv.symm ▸ dp a t)).injective

theorem sqrt_bd (x : ℝ) : Real.sqrt (1+x^2) ≤ 1+|x| := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [abs_nonneg x,sq_abs x]⟩
theorem dens_ge (a x : ℝ) : 1/(cut+|x-a|) ≤ dens a x := by
  have hh := cut_pos
  apply one_div_le_one_div_of_le (by positivity)
  have he := mul_le_mul_of_nonneg_left (sqrt_bd ((x-a)/cut)) hh.le
  rw [abs_div,abs_of_pos hh,mul_add,mul_one,mul_div_cancel₀ _ hh.ne'] at he
  exact he

theorem ramp_b {a x : ℝ} (ha : |a| ≤ 2) (hx : |x| ≤ 2) : |ramp a x| ≤ 400000 := by
  let t := (x-a)/cut
  have ht : |t| ≤ 4/cut := by
    rw [show |t| = |x-a|/cut by unfold t;rw [abs_div,abs_of_pos cut_pos]]
    exact div_le_div_of_nonneg_right (by linarith only [abs_sub x a,hx,ha]) cut_pos.le
  have high (w : ℝ) (hw : |w| ≤ 4/cut) : Real.arsinh w ≤ 400000 := by
    have hr : 1 ≤ 1/cut := (le_div_iff₀ cut_pos).mpr (by linarith only [cut_le])
    have hb : w + Real.sqrt (1+w^2) ≤ 10/cut := by
      simp only [div_eq_mul_inv] at hw hr ⊢
      linarith only [hw,hr,le_abs_self w,sqrt_bd w]
    rw [←Real.exp_arsinh] at hb
    have hg := Real.log_le_log (Real.exp_pos _) hb
    rw [Real.log_exp,Real.log_div (by norm_num) cut_pos.ne'] at hg
    have hj := logdec 30300
    change -10*30300 ≤ Real.log cut at hj
    linarith only [hg,hj,Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  have hz := high (-t) (by rwa [abs_neg])
  rw [Real.arsinh_neg] at hz
  exact abs_le.mpr ⟨neg_le.mp hz,high t ht⟩

theorem log_total {T a : ℝ} {f w : ℝ → ℝ} (few : Loop.few T f w 6) (hw : Continuous w)
    (hd : ∀ t, HasDerivAt f (w t) t) (hT : 0 < T)
    (hb : ∀ t, |f t| ≤ 2) (ha : |a| ≤ 2) :
    (∫ t in (0:ℝ)..T, dens a (f t) * |w t|) ≤ 5000000 := by
  let v := fun t => dens a (f t)*w t
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hv : Continuous v := ((dc _).comp hf).mul hw
  have he (t : ℝ) : HasDerivAt (ramp a ∘ f) (v t) t := (ramp_der _ _).comp _ (hd t)
  have hl : Loop.few T (ramp a ∘ f) v 6 := by
    intro b S hs
    rcases S.eq_empty_or_nonempty with hz|⟨t,ht⟩
    · simp [hz]
    exact few (f t) S (fun i hi => ⟨(hs i hi).1,ramp_inj a ((hs i hi).2.1.trans (hs t ht).2.1.symm),
      right_ne_zero_of_mul (hs i hi).2.2⟩)
  have hh := Variation.total hl hv he hT (fun t _ => abs_le.mp (ramp_b ha (hb t)))
  simp only [v,abs_mul,abs_of_pos (dp _ _),Nat.cast_ofNat] at hh
  linarith only [hh]
end Clear

end
end Quartic77.Upper
