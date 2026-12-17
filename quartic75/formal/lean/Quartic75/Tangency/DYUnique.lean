import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying odd coefficients on a half-interval

A one-sided estimate on a convergent real series suffices. Strip the
first k powers and extend the resulting series continuously to zero.
-/
namespace Quartic75.Unique
open Set Filter
open scoped Topology
noncomputable section

private def strip (c : ℕ → ℝ) (k j : ℕ) (v : ℝ) := c j * v^(2*(j-k))

private lemma strip_mul (c : ℕ → ℝ) (k : ℕ) (hk : ∀ j < k, c j = 0) (j : ℕ) (v : ℝ) :
    strip c k j v * v^(2*k+3) = c j * v^(2*j+3) := by
  unfold strip
  by_cases h : j < k
  · simp [hk j h]
  · rw [mul_assoc, ← pow_add, show 2*(j-k)+(2*k+3) = 2*j+3 by omega]

private lemma strip_sum (c : ℕ → ℝ) (k : ℕ) (hk : ∀ j < k, c j = 0)
    (v g : ℝ) (hv : 0 < v) (hs : HasSum (fun j => c j * v^(2*j+3)) g) :
    HasSum (fun j => strip c k j v) (g / v^(2*k+3)) := by
  have h (j : ℕ) : strip c k j v = (c j * v^(2*j+3)) / v^(2*k+3) :=
    (eq_div_iff (pow_ne_zero _ hv.ne')).mpr (strip_mul c k hk j v)
  simp_rw [h]
  exact hs.div_const _

private lemma strip_limit (c : ℕ → ℝ) (k : ℕ) (hk : ∀ j < k, c j = 0)
    (a g : ℝ) (ha : 0 < a) (hs : HasSum (fun j => c j * a^(2*j+3)) g) :
    Tendsto (fun v => ∑' j, strip c k j v) (𝓝[>] (0:ℝ)) (𝓝 (c k)) := by
  have h : ContinuousOn (fun v => ∑' j, strip c k j v) (Ioo (-a) a) := by
    refine continuousOn_tsum (fun j => ?_) (strip_sum c k hk a g ha hs).summable.norm ?_
    · unfold strip
      fun_prop
    · intro j v hv
      simp only [strip, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg v) (abs_lt.mpr hv).le _) (abs_nonneg _)
  have hz : (∑' j, strip c k j 0) = c k := by
    rw [tsum_eq_single k]
    · simp [strip]
    · intro j hj
      by_cases hjk : j < k
      · simp [strip, hk j hjk]
      · simp [strip, show 2*(j-k) ≠ 0 by omega]
  rw [← hz]
  exact (h.continuousAt (Ioo_mem_nhds (neg_neg_of_pos ha) ha)).tendsto.mono_left nhdsWithin_le_nhds

lemma vanish {c : ℕ → ℝ} {G : ℝ → ℝ} {D : ℝ}
    (hs : ∀ᶠ v in 𝓝[>] (0:ℝ), HasSum (fun j => c j * v^(2*j+3)) (G v))
    (he : ∀ᶠ v in 𝓝[>] (0:ℝ), |G v| ≤ D * v^26) : ∀ k < 12, c k = 0 := by
  have hp : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨a, ha, hs'⟩ := (hp.and hs).exists
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hd : ∀ j < k, c j = 0 := fun j hj => ih j hj (hj.trans hk)
    have hc := (strip_limit c k hd a (G a) ha hs').abs
    have ht : Tendsto (fun v : ℝ => D * v^(23-2*k)) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun v : ℝ => D * v^(23-2*k)) := by fun_prop
      simpa [show 23-2*k ≠ 0 by omega] using
        ((hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto hc ht
    filter_upwards [hs,he,hp] with v hsv hev hv
    rw [(strip_sum c k hd v (G v) hv hsv).tsum_eq, abs_div, abs_of_pos (pow_pos hv _),
      div_le_iff₀ (pow_pos hv _), mul_assoc, ← pow_add, show 23-2*k+(2*k+3)=26 by omega]
    exact hev

theorem coefficients {c d : ℕ → ℝ} {G : ℝ → ℝ} {D : ℝ}
    (hs : ∀ᶠ v in 𝓝[>] (0:ℝ), HasSum (fun n => c n * v^(2*n+3)) (G v))
    (he : ∀ᶠ v in 𝓝[>] (0:ℝ),
      |G v - ∑ n ∈ Finset.range 12, d n * v^(2*n+3)| ≤ D * v^26) :
    ∀ n < 12, c n = d n := by
  let b (n : ℕ) := if n < 12 then d n else 0
  have hb (v : ℝ) : HasSum (fun n => b n * v^(2*n+3))
      (∑ n ∈ Finset.range 12, d n * v^(2*n+3)) := by
    have ht : (∑ n ∈ Finset.range 12, b n * v^(2*n+3)) =
        ∑ n ∈ Finset.range 12, d n * v^(2*n+3) := by
      exact Finset.sum_congr rfl fun n hn => by simp [b, Finset.mem_range.mp hn]
    rw [← ht]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    simp only [Finset.mem_range] at hn
    simp [b, hn]
  have hf : ∀ᶠ v in 𝓝[>] (0:ℝ), HasSum (fun n => (c n - b n) * v^(2*n+3))
      (G v - ∑ n ∈ Finset.range 12, d n * v^(2*n+3)) := by
    filter_upwards [hs] with v hv
    simp only [sub_mul]
    exact hv.sub (hb v)
  intro n hn
  have hh := vanish (c := fun j => c j - b j) hf he n hn
  simpa [b, hn, sub_eq_zero] using hh

end
end Quartic75.Unique
