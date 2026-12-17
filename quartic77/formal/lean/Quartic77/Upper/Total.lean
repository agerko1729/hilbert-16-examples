import Quartic77.Upper.Span

/-! A scalar variation bound using only regular level crossings. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Variation
open MeasureTheory
variable {a b T : ℝ} {n : ℕ} {f w : ℝ → ℝ}

theorem total (few : Loop.few T f w n) (hw : Continuous w)
    (hd : ∀ t, HasDerivAt f (w t) t) (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, f t ∈ Icc a b) : (∫ t in (0:ℝ)..T, |w t|) ≤ (b-a)*n := by
  classical
  apply le_of_forall_pos_le_add
  intro ε he
  let τ := ε/T
  have hh : 0 < τ := div_pos he hT
  have hf := (isCompact_Icc : IsCompact (Icc 0 T)).uniformContinuousOn_of_continuous hw.continuousOn
  obtain ⟨δ,hδ,hd'⟩ := Metric.uniformContinuousOn_iff.mp hf τ hh
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  have hm' := (div_pos hT hδ).trans hm
  let d := T/m
  have dm : (m:ℝ)*d = T := mul_div_cancel₀ _ hm'.ne'
  have dp : 0 < d := div_pos hT hm'
  have dn : d < δ := (div_lt_iff₀ hm').mpr (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hm)
  let P := fun i : ℕ => (i:ℝ)*d
  have hp : Monotone P := fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) dp.le
  have pz : P 0 = 0 := by simp [P]
  have pm : P m = T := dm
  have hwidth (i : ℕ) : P (i+1)-P i = d := by simp only [P,Nat.cast_add,Nat.cast_one];ring
  have hp₁ (i : ℕ) : 0 ≤ P i := pz ▸ hp (Nat.zero_le i)
  have hp₂ {i : ℕ} (hi : i < m) : P (i+1) ≤ T := pm ▸ hp (Nat.succ_le_of_lt hi)
  let ok := fun i => ∀ t ∈ Icc (P i) (P (i+1)), w t ≠ 0
  let S := (Finset.range m).filter ok
  let A := fun i => ∫ t in P i..P (i+1), |w t|
  have h₀ := hb 0 ⟨le_rfl,hT.le⟩
  have ha : ∑ i ∈ S, A i ≤ (b-a)*n := by
    apply pieces few hw hd P hp S (h₀.1.trans h₀.2) hb
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    exact ⟨hp₁ i,hp₂ (Finset.mem_range.mp hi),hj⟩
  have hbad (i : ℕ) (hi : i < m) (hn : ¬ok i) : A i ≤ d*τ := by
    unfold ok at hn
    push Not at hn
    obtain ⟨u,hu,hz⟩ := hn
    have hg : Icc (P i) (P (i+1)) ⊆ Icc 0 T := Icc_subset_Icc (hp₁ _) (hp₂ hi)
    have hx (t : ℝ) (ht : t ∈ Icc (P i) (P (i+1))) : |w t| ≤ τ := by
      have du : dist t u < δ := by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,hwidth i,dn]
      simpa only [Real.dist_eq,hz,sub_zero] using (hd' t (hg ht) u (hg hu) du).le
    have hi := intervalIntegral.integral_mono_on (hp (Nat.le_succ i))
      (hw.abs.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const) hx
    rw [intervalIntegral.integral_const,smul_eq_mul,hwidth] at hi
    exact hi
  have hsum : ∑ i ∈ Finset.range m, A i = ∫ t in (0:ℝ)..T, |w t| := by
    simpa only [pm,pz] using intervalIntegral.sum_integral_adjacent_intervals
      (a:=P) (n:=m) (fun i _ => hw.abs.intervalIntegrable (μ:=volume) (P i) (P (i+1)))
  have hconst : ∑ _i ∈ Finset.range m, d*τ = ε := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,dm]
    exact mul_div_cancel₀ _ hT.ne'
  rw [←hsum,←hconst]
  apply le_trans _ (add_le_add_left ha _)
  unfold S
  rw [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hg
  · exact le_add_of_nonneg_right (mul_nonneg dp.le hh.le)
  · simpa only [zero_add] using hbad i (Finset.mem_range.mp hi) hg
end Variation

end
end Quartic77.Upper
