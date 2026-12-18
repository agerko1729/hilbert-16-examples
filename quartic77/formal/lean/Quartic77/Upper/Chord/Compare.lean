import Quartic77.Macro.HeightWindows
import Quartic77.Flow.Central

/-! # Rolle's theorem for the genuine divided return -/
namespace Center77.Upper
open Set Quartic77.Fixed
noncomputable section

/-- Uniform comparisons only on the specified section interval. -/
structure Estimate (D J : ℝ → ℝ) (X : Set ℝ) : Prop where
  diff : ∀ x ∈ X, DifferentiableAt ℝ D x
  value : ∀ x ∈ X, |D x-J x| ≤ 1/G
  slope : ∀ x ∈ X, |deriv D x-deriv J x| ≤ 1/G

def zeros (D : ℝ → ℝ) (I : Set ℝ) := {h ∈ I | D h = 0}

variable {D J : ℝ → ℝ} {X I : Set ℝ} {a b t : ℝ}

theorem genuine (j : Bool) : Estimate (disp j) Nominal.test Scalar.launch := by
  refine ⟨fun h hx => ?_,fun h hx => value j hx,fun h hx => slope j hx⟩
  exact (((strict j hx).hasDerivAt.sub (hasDerivAt_id' h)).div_const sigma).differentiableAt

theorem genuine_zeros (j : Bool) :
    zeros (disp j) Scalar.launch = {h ∈ Scalar.launch | ret j h = h} := by
  ext h
  change (_ ∧ (ret j h - h) / sigma = 0) ↔ _
  simp only [mem_setOf_eq,div_eq_zero_iff,sub_eq_zero,sigma_pos.ne',or_false]

theorem Estimate.small (h : Estimate D J X) (hx : t ∈ X) (hz : D t = 0) : |J t| ≤ 1/G := by
  simpa only [hz,zero_sub,abs_neg] using h.value t hx

theorem Estimate.restrict (h : Estimate D J X) (hu : I ⊆ X) : Estimate D J I :=
  ⟨fun x hx => h.diff x (hu hx),fun x hx => h.value x (hu hx),fun x hx => h.slope x (hu hx)⟩

theorem Estimate.pair (h : Estimate D J X) (hl : a < b) (hu : Icc a b ⊆ X)
    (ha : D a = 0) (hb : D b = 0) : ∃ t ∈ Ioo a b, |deriv J t| ≤ 1/G := by
  have hc : ContinuousOn D (Icc a b) :=
    fun x hx => (h.diff x (hu hx)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hz⟩ := exists_deriv_eq_zero hl hc (ha.trans hb.symm)
  refine ⟨t, ht, ?_⟩
  simpa only [hz,zero_sub,abs_neg] using h.slope t (hu (Ioo_subset_Icc_self ht))

theorem Estimate.strict (h : Estimate D J X) (ho : X.OrdConnected)
    (hd : ∀ t ∈ X, 1/G < |deriv J t|) : (zeros D X).Subsingleton := by
  intro a ha b hb
  wlog hw : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hw)).symm
  by_contra hn
  have hu := ho.out ha.1 hb.1
  obtain ⟨t,ht,hz⟩ := h.pair (lt_of_le_of_ne hw hn) hu ha.2 hb.2
  exact (hd t (hu (Ioo_subset_Icc_self ht))).not_ge hz

/-- Estimate after reversing the launch coordinate. -/
def domain := (fun F => Chart.T-F) ⁻¹' Scalar.launch
def actual (j : Bool) (F : ℝ) := disp j (Chart.T-F)

theorem nominal_diff {h : ℝ} (hh : h ∈ Scalar.launch) : DifferentiableAt ℝ Nominal.test h := by
  apply (Scalar.nominal_deriv (bounds false) hh).differentiableAt.congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ ht => (Nominal.period false ht).symm)

theorem at_height (j : Bool) : Estimate (actual j) Low77.test domain := by
  let d := fun F : ℝ => Chart.T-F
  have hd (F : ℝ) := (hasDerivAt_id' F).const_sub Chart.T
  have he := genuine j
  refine ⟨fun F h => (he.diff _ h).comp F (hd F).differentiableAt,fun F h => he.value _ h,?_⟩
  intro F h
  have h₁ := ((he.diff _ h).hasDerivAt.comp F (hd F)).deriv
  have h₂ := ((nominal_diff h).hasDerivAt.comp F (hd F)).deriv
  change |deriv ((disp j) ∘ d) F - deriv (Nominal.test ∘ d) F| ≤ 1/G
  rw [h₁,h₂,mul_neg_one,mul_neg_one,neg_sub_neg,abs_sub_comm]
  exact he.slope _ h

end
end Center77.Upper
