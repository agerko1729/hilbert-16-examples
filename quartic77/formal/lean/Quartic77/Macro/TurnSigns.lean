import Quartic77.Macro.HeightWindows
import Quartic77.Macro.TurnContact

/-!
# Signs from a center probe and the integrating factor

The computed slope expression equals the derivative of the weighted
displacement up to a strictly positive multiplier.
-/
namespace Low77.Turn
open Quartic77.Fixed Set
noncomputable section

def margin : ℝ := 1/10^27
def within (f : ℝ) := Icc (f-margin) (f+margin)
theorem margin_pos : 0 < margin := by unfold margin; positivity
theorem tolerance : 1/Center77.G ≤ 1/10^40 :=
  one_div_le_one_div_of_le (by positivity) (Center77.G_ge _ (by decide))

structure Probe (f sig : ℝ) : Prop where
  direction : |sig| = 1
  regular : ∀ F ∈ within f, Regular F
  small : |test f| ≤ 1/10^35
  slope : ∀ F ∈ within f, 1/10^10 ≤ sig*testS F

variable {f sig x y : ℝ}
def factor (f x : ℝ) := Real.exp (2789*(x-f))
def weighted (f sig x : ℝ) := factor f x*(sig*test x)

theorem factor_range (hx : x ∈ within f) : 1/2 ≤ factor f x ∧ factor f x ≤ 3 := by
  change f-1/10^27 ≤ x ∧ x ≤ f+1/10^27 at hx
  exact ⟨le_trans (by linarith only [hx.1]) (Real.add_one_le_exp _),
    (Real.exp_le_exp.mpr (by linarith only [hx.2])).trans Real.exp_one_lt_three.le⟩

theorem Probe.deriv_weight (h : Probe f sig) (hx : x ∈ within f) :
    HasDerivAt (weighted f sig) (factor f x * (2789*(sig*testS x))) x := by
  have hd := (h.regular x hx).high.span.good.test_has.differentiableAt.hasDerivAt
  have ha := (((hasDerivAt_id' x).sub_const f).const_mul 2789).exp
  apply (ha.mul (hd.const_mul sig)).congr_deriv
  rw [(h.regular x hx).testS]
  unfold factor
  ring

theorem Probe.separation (h : Probe f sig) (hl : x ∈ within f) (hr : y ∈ within f) (hw : x ≤ y) :
    (y-x)/10^7 ≤ weighted f sig y - weighted f sig x := by
  have hc : ContinuousOn (weighted f sig) (within f) :=
    fun _ ht => (h.deriv_weight ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (weighted f sig) (interior (within f)) :=
    fun _ ht => (h.deriv_weight (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hr' : ∀ s ∈ interior (within f), 1/10^7 ≤ deriv (weighted f sig) s := by
    intro s hs
    have hp := interior_subset hs
    rw [(h.deriv_weight hp).deriv]
    have hg := mul_le_mul (factor_range hp).1 (h.slope _ hp) (by positivity)
      (show 0 ≤ factor f s from (Real.exp_pos _).le)
    linarith only [hg]
  have he := (show Convex ℝ (within f) from convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    hc hd hr' x hl y hr hw
  linarith only [he]

theorem Probe.pair (h : Probe f sig) : HeightPair (f-margin) (f+margin) := by
  have ho : f-margin < f+margin := by linarith only [margin_pos]
  have hm : f ∈ within f := ⟨by linarith only [margin_pos],by linarith only [margin_pos]⟩
  have hl : f-margin ∈ within f := ⟨le_rfl,ho.le⟩
  have hr : f+margin ∈ within f := ⟨ho.le,le_rfl⟩
  have he : weighted f sig f = sig*test f := by simp [weighted,factor]
  have hc : |weighted f sig f| ≤ 1/10^35 := by rw [he,abs_mul,h.direction,one_mul]; exact h.small
  have eq : margin = 1/10^27 := rfl
  have h₁ := h.separation hl hm hm.1
  have h₂ := h.separation hm hr hm.2
  have hn : weighted f sig (f-margin) ≤ -(1/10^35) := by
    linarith only [eq,(abs_le.mp hc).2,h₁]
  have hp : 1/10^35 ≤ weighted f sig (f+margin) := by
    linarith only [eq,(abs_le.mp hc).1,h₂]
  have hneg : sig*test (f-margin) < 0 := neg_of_mul_neg_right
    (lt_of_le_of_lt hn (by norm_num)) (Real.exp_pos _).le
  have hpos : 0 < sig*test (f+margin) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) hp) (Real.exp_pos _).le
  have hh : sig^2 = 1 := by rw [←sq_abs,h.direction,one_pow]
  have hsign : test (f-margin)*test (f+margin) < 0 := by
    have he' := mul_neg_of_neg_of_pos hneg hpos
    rw [show sig*test (f-margin) * (sig*test (f+margin)) =
      sig^2*(test (f-margin)*test (f+margin)) by ring,hh,one_mul] at he'
    exact he'
  have bottom (t : ℝ) (ht : t ∈ within f) (hu : 1/10^35 ≤ |weighted f sig t|) :
      1/Center77.G < |test t| := by
    rw [weighted,abs_mul,abs_mul,h.direction,one_mul,abs_of_pos (show 0 < factor f t from Real.exp_pos _)] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right (factor_range ht).2 (abs_nonneg (test t)),tolerance]
  refine ⟨ho,fun t ht => (h.regular t ht).high.span.good,hsign,
    bottom _ hl (by linarith only [hn,neg_le_abs (weighted f sig (f-margin))]),
    bottom _ hr (hp.trans (le_abs_self _)),?_⟩
  intro t ht hv
  have ht' := Ioo_subset_Icc_self ht
  have hq := (h.regular t ht').testS
  have ha : sig*test t ≤ |test t| := by
    simpa only [abs_mul,h.direction,one_mul] using le_abs_self (sig*test t)
  have hb : sig*deriv test t ≤ |deriv test t| := by
    simpa only [abs_mul,h.direction,one_mul] using le_abs_self (sig*deriv test t)
  rw [hq] at hb ⊢
  linarith only [hb,ha,hv,tolerance,h.slope t ht']

end
end Low77.Turn
