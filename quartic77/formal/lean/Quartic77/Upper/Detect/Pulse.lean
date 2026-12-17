import Quartic77.Upper.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A single interval of positive values determined by unique transverse crossings. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
set_option maxRecDepth 8192
variable {T a b : ℝ} {f : ℝ → ℝ}
theorem right_nonneg (hf : DifferentiableAt ℝ f a) (hab : a<b)
    (hg : ∀ t∈Ioo a b,f a ≤ f t) : 0 ≤ deriv f a := by
  apply ge_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (sub_pos.mpr hab)).filter_mono nhdsWithin_le_nhds] with y hy hz
  change 0 < y at hy
  exact mul_nonneg (inv_nonneg.mpr hy.le) (sub_nonneg.mpr (hg (a+y) ⟨by linarith,by linarith⟩))

structure Pulse (T : ℝ) (f : ℝ → ℝ) where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  ab : a ≤ b
  hb : b ≤ T
  good : ∀ t∈Icc 0 T, 0 < f t ↔ t∈Ioo a b
  ends : a<b → f a = 0 ∧ f b = 0 ∧ 0 < deriv f a ∧ deriv f b < 0
  touch : ∀ t∈Icc 0 T,f t=0 → a<b

structure Trigger (T : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < T
  cont : Continuous f
  first : f 0 < 0
  last : f T < 0
  der : ∀ t, f t=0 → deriv f t ≠ 0
  uniq : ∀ t∈Ioo 0 T,∀ u∈Ioo 0 T,f t=0 → f u=0 → (0 < deriv f t ↔ 0 < deriv f u) → t=u

theorem Trigger.pulse (h : Trigger T f) : Nonempty (Pulse T f) := by
  by_cases hq : ∃ u∈Icc 0 T,0 < f u
  swap
  · push Not at hq
    refine ⟨0,0,le_rfl,le_rfl,h.pos.le,?_,(fun hn => (lt_irrefl _ hn).elim),?_⟩
    · intro t ht
      simp only [Ioo_self,mem_empty_iff_false,iff_false]
      exact not_lt.mpr (hq t ht)
    intro t ht he
    have hl : 0<t := lt_of_le_of_ne ht.1 (by rintro rfl; exact h.first.ne he)
    have hr : t<T := lt_of_le_of_ne ht.2 (by rintro rfl; exact h.last.ne he)
    have hm : IsLocalMax f t := by
      filter_upwards [Icc_mem_nhds hl hr] with s hs
      exact (hq s hs).trans_eq he.symm
    exact ((h.der _ he) (hm.hasDerivAt_eq_zero (differentiableAt_of_deriv_ne_zero (h.der _ he)).hasDerivAt)).elim
  obtain ⟨u,hu,hu'⟩ := hq
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Ioo hu.1 h.cont.continuousOn ⟨h.first,hu'⟩
  obtain ⟨b,hb,hfb⟩ := intermediate_value_Ioo' hu.2 h.cont.continuousOn ⟨h.last,hu'⟩
  have hab := ha.2.trans hb.1
  have ra : a ∈ Ioo 0 T := ⟨ha.1,hab.trans hb.2⟩
  have rb : b ∈ Ioo 0 T := ⟨ha.1.trans hab,hb.2⟩
  have dn : ¬ (0 < deriv f a ↔ 0 < deriv f b) := fun he => hab.ne (h.uniq a ra b rb hfa hfb he)
  have allzero {t : ℝ} (ht : t∈Ioo 0 T) (he : f t=0) : t=a ∨ t=b := by
    by_cases hv : 0 < deriv f t ↔ 0 < deriv f a
    · exact .inl (h.uniq t ht a ra he hfa hv)
    · exact .inr (h.uniq t ht b rb he hfb (by tauto))
  have inn (t : ℝ) (ht : t∈Ioo a b) : 0 < f t := by
    by_contra! hg
    obtain ⟨v,hv,hv'⟩ := isPreconnected_Ioo.intermediate_value ht ⟨ha.2,hb.1⟩ h.cont.continuousOn ⟨hg,hu'.le⟩
    exact (allzero ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩ hv').elim hv.1.ne' hv.2.ne
  have good (t : ℝ) (ht : t∈Icc 0 T) : 0 < f t ↔ t∈Ioo a b := by
    refine ⟨fun hg => ⟨?_,?_⟩,inn t⟩
    · by_contra! hh
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo ht.1 h.cont.continuousOn ⟨h.first,hg⟩
      have hi := hv.2.trans_le hh
      exact (allzero ⟨hv.1,hi.trans ra.2⟩ hv').elim hi.ne (hi.trans hab).ne
    · by_contra! hh
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' ht.2 h.cont.continuousOn ⟨h.last,hg⟩
      have hi := hh.trans_lt hv.1
      exact (allzero ⟨rb.1.trans hi,hv.2⟩ hv').elim (hab.trans hi).ne' hi.ne'
  have hp : 0 < deriv f a := by
    have he := h.der a hfa
    refine lt_of_le_of_ne (right_nonneg (differentiableAt_of_deriv_ne_zero he) hab ?_) he.symm
    exact fun t ht => hfa.le.trans (inn t ht).le
  have hn : deriv f b < 0 := lt_of_le_of_ne (le_of_not_gt (fun ht => dn (iff_of_true hp ht))) (h.der b hfb)
  exact ⟨a,b,ha.1.le,hab.le,hb.2.le,good,fun _ => ⟨hfa,hfb,hp,hn⟩,fun _ _ _ => hab⟩
end Detect

end
end Quartic77.Upper
