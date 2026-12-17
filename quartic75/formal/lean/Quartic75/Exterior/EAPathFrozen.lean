import Quartic75.Exterior.EAPath

/-! # Variation along a single ray through a limiting wall segment -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

def slew (j : Bool) (w u : ℝ) := 1 + (R0 j u-M)*(3*(step w)^2/(M-cut))

lemma slew_bounds {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    0 ≤ slew j w u ∧ slew j w u ≤ coeff j w u := by
  have hh := Speed.excess j u
  have hp := step_nn hs
  have hq := step_le hw.2
  have he := Speed.mcut
  have hr : 3*(step w)^2 ≤ 1+step w+(step w)^2 := by nlinarith only [hp,hq]
  unfold slew coeff
  rw [←mul_div_assoc]
  exact ⟨by have := hh.1; positivity,add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hh.1) he.le) _⟩

lemma slew_up {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    (w-w0)*slew j w u ≤ (1/2)*Z j w u := by
  have h₁ : 6*(w-w0) ≤ w-cut := by
    unfold M at hw
    unfold w0 cut
    linarith only [hw.2]
  have h₂ : (w-w0)*3/(M-cut) ≤ (1/2)*step w := by
    rw [step,←mul_div_assoc,div_le_div_iff_of_pos_right Speed.mcut]
    linarith only [h₁]
  have h₃ : w-w0 ≤ (1/2)*w := by
    unfold M at hw
    unfold w0
    linarith only [hw.2]
  have he := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Speed.excess j u).1 (sq_nonneg (step w)))
  rw [Z_large hs,slew]
  convert add_le_add h₃ he using 1 <;> ring

lemma slew_lo {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    -((w-w0)*slew j w u) ≤ R0 j u-Z j w u := by
  rw [Z_gap hw hs,show -((w-w0)*slew j w u) = (w0-w)*slew j w u by ring]
  exact mul_le_mul (sub_le_sub_right (show w0 ≤ M by norm_num [w0,M]) w)
    (slew_bounds hw hs).2 (slew_bounds hw hs).1 (sub_nonneg.mpr hw.2)

lemma idle (h : Path j f g x v) (hv : v=0) : Speed g x 0 := ⟨_,h.hg,by rw [hv,abs_zero]⟩

lemma idle_z (h : Path j f g x v) (hv : v=0) (hs : cut ≤ ω) :
    HasDerivAt (fun y => Z j (f y) (g y)) (dw*slew j ω u₀) x := by
  apply (Speed.Z_der h.hf (Speed.qR0 j (h.idle hv)).idle).congr_deriv
  rw [max_eq_left (step_nn hs),slew]
  ring

lemma idle_l (h : Path j f g x v) (hv : v=0) {i : ℝ}
    (hz : HasDerivAt (fun y => Z j (f y) (g y)) i x) :
    HasDerivAt (fun y => lam j (f y) (g y)) (-i/(2*b)) x := by
  have hn := (Speed.ay j (h.idle hv)).idle
  have he := ((((hn.pow 2).const_mul (d^2)).const_add (1-d^2)).sub hz)
  have hp : 1-d^2+d^2*ν^2-z ≠ 0 := (Real.sqrt_pos.mp h.dp).ne'
  apply ((hn.const_mul d).add (he.sqrt hp)).congr_deriv
  simp [D]

lemma idle_k (h : Path j f g x v) (hv : v=0) {i : ℝ}
    (hl : HasDerivAt (fun y => lam j (f y) (g y)) i x) :
    HasDerivAt (fun y => k j (f y) (g y)) (a j u₀*(l-lam0 j u₀+(l+lam1 j u₀))*i) x := by
  have he := h.idle hv
  have h₁ := (Speed.qa j he).idle
  have h₂ := (Speed.qleft j he).idle
  have h₃ := (Speed.qright j he).idle
  apply ((h₁.mul (hl.sub h₂)).mul (hl.add h₃)).congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

lemma ratio_k (h : Path j f g x v) {i : ℝ} (hi : -i ≤ q₀-z) :
    a j u₀*(l-lam0 j u₀+(l+lam1 j u₀))*(-i/(2*b)) ≤ 2*κ := by
  have ha := (a_bounds j u₀).1
  have hl := sub_nonneg.mpr (lam_order (j:=j) (u:=u₀) h.strip)
  have hr : l-lam0 j u₀ ≤ l+lam1 j u₀ := by
    linarith only [(lam_pos j u₀).1,(lam_pos j u₀).2]
  have hb := h.dp
  have hq : -i/(2*b) ≤ l-lam0 j u₀ := by
    rw [lam_gap h.strip]
    apply le_trans (div_le_div_of_nonneg_right hi (by positivity))
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Z_strip h.strip).2)
      (by linarith only [hb,(D0_bounds j u₀).1])
      (by linarith only [D_order (j:=j) (u:=u₀) h.strip])
  have h₁ : 0 ≤ a j u₀ := by linarith only [ha]
  have h₂ : 0 ≤ l-lam0 j u₀+(l+lam1 j u₀) := by linarith only [hr,hl]
  have hu := mul_le_mul_of_nonneg_left hq (mul_nonneg h₁ h₂)
  have hv := mul_le_mul_of_nonneg_left hr (mul_nonneg h₁ hl)
  unfold k
  linarith only [hu,hv]

theorem frozen (h : Path j f g x v) (hv : v=0) (hs : cut ≤ ω) : -1 ≤ slope := by
  have hz := h.idle_z hv hs
  have hl := h.idle_l hv hz
  have hk := h.idle_k hv hl
  rw [h.score hz hk]
  have hu := (div_le_iff₀ h.zp).mpr (slew_up (j:=j) (u:=u₀) h.strip hs)
  have hd := (div_le_iff₀ h.kp).mpr (h.ratio_k (slew_lo h.strip hs))
  have he := div_le_div_of_nonneg_right hd Chart.m_pos.le
  have hh : 2/Chart.m ≤ 1/2 := (div_le_iff₀ Chart.m_pos).mpr (by linarith only [Chart.m_bounds.1])
  linarith only [hu,he,hh]
end Path
end
end Annular75
