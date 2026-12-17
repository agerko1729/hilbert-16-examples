import Quartic77.Upper.Index

/-! Across a strip of transverse crossings the index changes strictly. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
open MeasureTheory
variable (l : Loop) {a b c s t u r : ℝ}

def strip (a b c s r : ℝ) : Prop :=
  ∀ t ∈ Icc 0 l.T, |(l.z t).1-a| ≤ r → b-r ≤ (l.z t).2 → (l.z t).2 ≤ c+r → 0 < s * (l.V t).1

theorem widen (h : l.strip a b c s 0) : ∃ r > 0, l.strip a b c s r := by
  have hz := l.continuous
  have hv := l.cont
  let P : ℝ → ℝ → Prop := fun r t =>
    |(l.z t).1-a| ≤ r → b-r ≤ (l.z t).2 → (l.z t).2 ≤ c+r → 0 < s*(l.V t).1
  have hop : IsOpen {p : ℝ × ℝ | P p.1 p.2} := by
    simp only [P,imp_iff_not_or,not_le]
    change IsOpen ({p : ℝ × ℝ | p.1 < |(l.z p.2).1-a|} ∪
      ({p : ℝ × ℝ | (l.z p.2).2 < b-p.1} ∪
      ({p : ℝ × ℝ | c+p.1 < (l.z p.2).2} ∪ {p : ℝ × ℝ | 0 < s*(l.V p.2).1})))
    repeat' apply IsOpen.union
    all_goals apply isOpen_lt <;> fun_prop
  have hi := (isCompact_Icc : IsCompact (Icc 0 l.T)).eventually_forall_of_forall_eventually
    (x₀:=0) (P:=P) (fun j hj => hop.mem_nhds (h j hj))
  obtain ⟨w,hw,he⟩ := Metric.eventually_nhds_iff.mp hi
  refine ⟨w/2,by linarith,he ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hw)]
  linarith

theorem index_ne (hb : l.Safe (a,b) r) (hc : l.Safe (a,c) r)
    (hs : l.strip a b c s r) (ht : t ∈ Icc 0 l.T)
    (hx : (l.z t).1 = a) (hy : b+r ≤ (l.z t).2) (hy' : (l.z t).2 ≤ c-r) :
    l.index (a,b) ≠ l.index (a,c) := by
  have hr := hb.1
  have hh : b ≤ c := by linarith
  let f := fun t => s*(l.cross (a,b) r t - l.cross (a,c) r t)
  have eq (u : ℝ) : f u = Step.bump r a (l.z u).1 * (s*(l.V u).1) *
      (Step.jump r b (l.z u).2 - Step.jump r c (l.z u).2) := by
    dsimp [f,cross,dx,Y];ring
  have val (u : ℝ) (hu : u ∈ Ioc 0 l.T) : 0 ≤ f u := by
    rw [eq]
    rcases le_total r |(l.z u).1-a| with h₁|h₁
    · rw [Step.bump_far hr h₁,zero_mul,zero_mul]
    rcases le_total (l.z u).2 (b-r) with h₂|h₂
    · rw [Step.jump_left hr h₂,Step.jump_left hr (by linarith only [h₂,hh]),sub_self,mul_zero]
    rcases le_total (c+r) (l.z u).2 with h₃|h₃
    · rw [Step.jump_right hr h₃,Step.jump_right hr (by linarith only [h₃,hh]),sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (Step.bump_nn hr _ _) (hs u (Ioc_subset_Icc_self hu) h₁ h₂ h₃).le)
      (sub_nonneg.mpr (Step.jump_compare hr hh _))
  have mid : 0 < f t := by
    rw [eq,hx,Step.jump_right hr hy,Step.jump_left hr hy',sub_zero,mul_one]
    apply mul_pos (Step.bump_here hr a)
    exact hs _ ht (by simpa [hx] using hr.le) (by linarith) (by linarith)
  have h₁ := l.cross_cont (a,b) r
  have h₂ := l.cross_cont (a,c) r
  have h₃ : Continuous f := continuous_const.mul (h₁.sub h₂)
  have hp := intervalIntegral.integral_pos l.pos h₃.continuousOn val ⟨t,ht,mid⟩
  unfold f at hp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _)] at hp
  change 0 < s*(l.number (a,b) r-l.number (a,c) r) at hp
  rw [←l.index_eq hb,←l.index_eq hc] at hp
  intro e
  rw [e,sub_self,mul_zero] at hp
  exact lt_irrefl _ hp
end Loop

end
end Quartic77.Upper
