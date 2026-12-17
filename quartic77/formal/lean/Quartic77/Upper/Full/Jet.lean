import Quartic77.Upper.Full.Markov

/-! Quantitative vanishing of a bounded polynomial. -/
namespace Quartic77.PolyBound
open Polynomial Set
noncomputable section
set_option autoImplicit false

private lemma close_unit {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ x, |x| ≤ 1 → x ≠ 0 → f x ≤ g x) : ∀ x, |x| ≤ 1 → f x ≤ g x := by
  intro x hx
  by_cases z : x=0
  · subst x
    have hs : closure (Ioo (0:ℝ) 1) ⊆ {x | f x ≤ g x} := by
      refine closure_minimal ?_ (isClosed_le hf hg)
      intro y hy
      exact hb y (by rw [abs_of_pos hy.1]; exact hy.2.le) hy.1.ne'
    apply hs
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  · exact hb x hx z

private lemma quotient {p : Polynomial ℝ} (h : p.eval 0=0) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree ∧ ∀ x, p.eval x=x*q.eval x := by
  have hr : p.IsRoot 0 := h
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hr
  rw [C_0,sub_zero] at hq
  refine ⟨q,?_,?_⟩
  · by_cases hz : q=0
    · simp [hz]
    · rw [hq,natDegree_mul X_ne_zero hz]; omega
  · intro x; rw [hq,eval_mul,eval_X]

theorem jet {p : Polynomial ℝ} {n k : ℕ} {B C : ℝ} (hd : p.natDegree ≤ n)
    (hb : ∀ x, |x| ≤ 1 → |p.eval x| ≤ B)
    (hc : ∀ x, |x| ≤ 1 → |p.eval x| ≤ C*|x|^k) :
    ∀ x, |x| ≤ 1 → |p.eval x| ≤ (2*(n:ℝ)^2)^k * B * |x|^k := by
  induction k generalizing p B with
  | zero => simpa using hb
  | succ k ih =>
    have h0 : p.eval 0 = 0 := by
      have h := hc 0 (by norm_num)
      simpa using h
    obtain ⟨q,hq,he⟩ := quotient h0
    have hcts : Continuous (fun x => |q.eval x|) :=
      continuous_iff_continuousAt.mpr fun x => (q.hasDerivAt x).continuousAt.abs
    have hq₁ : ∀ x, |x| ≤ 1 → |q.eval x| ≤ 2*(n:ℝ)^2*B := by
      apply close_unit hcts continuous_const
      intro x hx hz
      have h := variation hd hb hx (by norm_num : |(0:ℝ)| ≤ 1)
      rw [h0,sub_zero,sub_zero,he,abs_mul,mul_comm |x|] at h
      exact le_of_mul_le_mul_right h (abs_pos.mpr hz)
    have hq₂ : ∀ x, |x| ≤ 1 → |q.eval x| ≤ C*|x|^k := by
      apply close_unit hcts (continuous_const.mul (continuous_abs.pow k))
      intro x hx hz
      have h := hc x hx
      rw [he,abs_mul,mul_comm |x|,pow_succ,←mul_assoc] at h
      exact le_of_mul_le_mul_right h (abs_pos.mpr hz)
    intro x hx
    have e := ih (hq.trans hd) hq₁ hq₂ x hx
    rw [he,abs_mul]
    refine (mul_le_mul_of_nonneg_left e (abs_nonneg x)).trans_eq ?_
    rw [pow_succ,pow_succ]
    ring

end
end Quartic77.PolyBound
