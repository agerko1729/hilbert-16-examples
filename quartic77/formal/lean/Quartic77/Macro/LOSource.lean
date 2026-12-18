import Quartic77.Flow.Oval

/-! # Public representatives of the two implicit coordinates in the oval potential -/

namespace Low77.Source
open Quartic77.Fixed Quartic77.Fixed.Dyadic Quartic77.Fixed.Dyadic.ChordForm Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false
noncomputable section

def balance (f C t : ℝ) := C * Real.exp t - Real.exp (Chart.m * (f-t))

lemma increasing (f : ℝ) {C : ℝ} (hC : 0 < C) : StrictMono (balance f C) := by
  intro x y h
  unfold balance
  exact sub_lt_sub (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hC)
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left h f) Chart.m_pos))

lemma surjective (f : ℝ) {C : ℝ} (hC : 0 < C) : Function.Surjective (balance f C) := by
  intro x
  let u := min 0 (f-(C-x)/Chart.m)
  let v := max f ((x+1)/C)
  have hl : balance f C u ≤ x := by
    have h₁ : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
    have h₂ : (C-x)/Chart.m ≤ f-u := by
      have h : u ≤ f-(C-x)/Chart.m := min_le_right _ _
      linarith only [h]
    unfold balance
    linarith only [mul_le_mul_of_nonneg_left h₁ hC.le,
      (div_le_iff₀ Chart.m_pos).mp h₂,Real.add_one_le_exp (Chart.m*(f-u))]
  have hr : x ≤ balance f C v := by
    have h₁ : Real.exp (Chart.m*(f-v)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le (sub_nonpos.mpr (le_max_left _ _)))
    have h₂ : (x+1)/C ≤ v := le_max_right _ _
    unfold balance
    linarith only [hC,h₁,(div_le_iff₀ hC).mp h₂,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) hC.le]
  have hc : Continuous (balance f C) := by unfold balance; fun_prop
  exact intermediate_value_univ u v hc ⟨hl,hr⟩

def iso (f : ℝ) {C : ℝ} (hC : 0 < C) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (increasing f hC) (surjective f hC)

def logQ (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  (iso f hC).symm (C-1+D*x^2)

lemma logQ_cont (f D : ℝ) {C : ℝ} (hC : 0 < C) : Continuous (logQ f D hC) :=
  (iso f hC).symm.continuous.comp (by fun_prop)

def Z (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) := Real.exp (logQ f D hC x)
def K (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) := Real.exp (Chart.m * (f-logQ f D hC x))

lemma recover {f D C x z k : ℝ} (hC : 0 < C) (hz : 0 < z) (hk : 0 < k)
    (he : Real.log z + Real.log k / Chart.m = f) (hc : C*z-k = C-1+D*x^2) :
    Z f D hC x = z ∧ K f D hC x = k := by
  have hm := Chart.m_pos.ne'
  have h : Real.exp (Chart.m * (f - Real.log z)) = k := by
    rw [← he,add_sub_cancel_left,mul_div_cancel₀ _ hm,Real.exp_log hk]
  have hd : iso f hC (Real.log z) = C-1+D*x^2 := by
    change balance f C (Real.log z) = _
    rw [balance,Real.exp_log hz,h,hc]
  have hl : logQ f D hC x = Real.log z := by
    rw [logQ,← hd,OrderIso.symm_apply_apply]
  rw [Z,K,hl,Real.exp_log hz,h]
  exact ⟨rfl,rfl⟩

def density (A : ℝ → ℝ) (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  let z := Z f D hC x
  let k := K f D hC x
  A z * (2*D*x^2) / (z*k*(C*z+Chart.m*k))

lemma density_cont {A : ℝ → ℝ} (hA : Continuous A) (f D : ℝ) {C : ℝ} (hC : 0 < C) :
    Continuous (density A f D hC) := by
  have hl := logQ_cont f D hC
  have hz : Continuous (Z f D hC) := hl.rexp
  have hk : Continuous (K f D hC) := (continuous_const.mul (continuous_const.sub hl)).rexp
  have hn (x : ℝ) : Z f D hC x * K f D hC x * (C*Z f D hC x + Chart.m*K f D hC x) ≠ 0 := by
    have h₁ : 0 < Z f D hC x := Real.exp_pos _
    have h₂ : 0 < K f D hC x := Real.exp_pos _
    have hm := Chart.m_pos
    positivity
  unfold density
  exact ((hA.comp hz).mul (continuous_const.mul (continuous_id.pow 2))).div
    ((hz.mul hk).mul ((continuous_const.mul hz).add (continuous_const.mul hk))) hn

def term (A : ℝ → ℝ) (f D : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :=
  ∫ t in 0..x, density A f D hC t

end
end Low77.Source
