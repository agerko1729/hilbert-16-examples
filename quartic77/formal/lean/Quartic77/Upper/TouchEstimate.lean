import Quartic77.Upper.TouchFormB
import Quartic77.Upper.TouchAlpha

/-! Uniform comparison of the smooth parts on either side of the limiting height. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
def smoothZ (t h : ℝ) := ang.shift t h/Chart.m-gamma*I t h
theorem Z_eq (t h : ℝ) : Z t h = Real.log (L t h)+smoothZ t h := by unfold Z smoothZ;ring

private theorem area {g : ℝ → ℝ} {R : ℝ} (t : ℝ) (hf : ∀ u, |g u| ≤ R) :
    |-(∫ s in t..t+Real.pi, g s)/2| ≤ R*10 := by
  have h₀ := (abs_nonneg _).trans (hf t)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=t+Real.pi)
    (f:=g) (fun s _ => hf s)
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos Real.pi_pos] at hb
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb,mul_le_mul_of_nonneg_left Real.pi_le_four h₀,h₀]

namespace Bound
open Const
local infixl:65 " ⊕ᵈ " => Duo.plus
local infixl:65 " ⊖ᵈ " => Duo.minus
local infixl:70 " ⊗ᵈ " => Duo.prod
variable (t : ℝ) {h k : ℝ} (hh : h ∈ band) (hk : k ∈ band)
include hh hk

theorem primitive {n : ℕ} {f : ℝ → ℝ → ℝ} (hc : COne f)
    (hb : ∀ t, Duo |h-k| n (f t h) (f t k)) :
    Duo |h-k| (n+1) (prim f t h) (prim f t k) := by
  have hv := area (g:=fun u => f u h-f u k) t (fun s => (hb s).sub)
  rw [intervalIntegral.integral_sub ((hc.cont hh).intervalIntegrable _ _)
    ((hc.cont hk).intervalIntegrable _ _)] at hv
  constructor <;> unfold prim <;> rw [pow_succ]
  · exact area t (fun s => (hb s).fst)
  · exact area t (fun s => (hb s).snd)
  · rw [←sub_div,neg_sub_neg,←neg_sub]
    exact hv.trans_eq (by ring)
theorem bOdd : Duo |h-k| 150 (odd t h) (odd t k) :=
  primitive t hh hk cur_one (fun u => cur u hh hk)
theorem iprim : Duo |h-k| 130 (prim (ang.n false) t h) (prim (ang.n false) t k) :=
  primitive t hh hk (n_one false) (fun u => bn u hh hk false)
theorem bI : Duo |h-k| 131 (I t h) (I t k) :=
  iprim t hh hk ⊕ᵈ ev t hh hk

theorem bgau : Duo |h-k| 151 (gauge t h) (gauge t k) :=
  bOdd t hh hk ⊕ᵈ ev t hh hk

theorem bw : Duo |h-k| 59 (w t h) (w t k) := by
  simp only [w,div_eq_mul_inv]
  exact bt t hh hk ⊗ᵈ abi t hh hk

theorem kap : Duo |h-k| 152 (κ t h) (κ t k) :=
  bgau t hh hk ⊖ᵈ bw t hh hk

theorem biasB : Duo |h-k| 61 (bias t h) (bias t k) :=
  shift t hh hk ⊖ᵈ bgamma ⊗ᵈ bw t hh hk

theorem bv (i : Bool) : Duo |h-k| 135 (v i t h) (v i t k) := by
  have tt : Duo |h-k| 0 (tag i) (tag i) := small (by cases i <;> norm_num [tag])
  simp only [v,div_eq_mul_inv,mul_inv_rev]
  exact mu t hh hk i ⊖ᵈ ds t hh hk i ⊗ᵈ (mi ⊗ᵈ gi) ⊖ᵈ bw t hh hk ⊗ᵈ tt

theorem bP (i : Bool) : Duo |h-k| 133 (P i t h) (P i t k) := by
  simp only [P,div_eq_mul_inv]
  exact corr t hh hk i ⊕ᵈ bb t hh hk ⊗ᵈ dx t hh hk i ⊗ᵈ abi t hh hk

theorem chi (i : Bool) : Duo |h-k| 198 (χ i t h) (χ i t k) :=
  bP t hh hk i ⊖ᵈ biasB t hh hk ⊗ᵈ bv t hh hk i

theorem smoothZ : Duo |h-k| 133 (smoothZ t h) (smoothZ t k) := by
  simp only [Touch.smoothZ,div_eq_mul_inv]
  exact shift t hh hk ⊗ᵈ mi ⊖ᵈ bgamma ⊗ᵈ bI t hh hk

end Bound

end
end Full77.Touch
