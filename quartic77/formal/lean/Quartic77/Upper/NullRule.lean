import Quartic77.Upper.NullIntegral

/-! A local Bendixson criterion using a transverse nullcline in place of a plane integral. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Null
open MeasureTheory
variable {a b c d s : ℝ} {A B D v : ℝ → ℝ → ℝ}

variable {Γ : Set Plane} (l : Loop)
def form₀ (A B : ℝ → ℝ → ℝ) (t : ℝ) :=
  A (l.first t) (l.second t)*(l.V t).1+B (l.first t) (l.second t)*(l.V t).2

abbrev form (l : ChartLoop Γ) := form₀ l.toLoop

theorem some_vertical : ∃ t ∈ Icc 0 l.T, (l.V t).2 ≠ 0 := by
  obtain ⟨p,hp,hu⟩ := l.compact.exists_isMaxOn ⟨_,mem_range_self 0⟩ continuous_fst.continuousOn
  rw [←l.cover 0, zero_add] at hp
  obtain ⟨t,ht,ht'⟩ := hp
  have hh : IsLocalMax l.first t :=
    Eventually.of_forall (fun j => by change (l.z j).1 ≤ (l.z t).1;rw [ht'];exact hu (mem_range_self j))
  have he := hh.hasDerivAt_eq_zero (first_der (l.der t))
  exact ⟨t,ht,fun h' => l.nonzero t (Prod.ext he h')⟩

namespace Rule
variable (h : Rule a b c d s A B D v)
include h
theorem avoid_scaled {e : ℝ} (hn : e ≠ 0) (hx : ∀ t, l.first t ∈ Ioo a b) (hy : ∀ t, l.second t ∈ Icc c d)
    (hv : ∀ t, ∃ r : ℝ, 0 < r ∧ e*(l.V t).2 = r*v (l.first t) (l.second t))
    (hz : ∫ t in (0:ℝ)..l.T, form₀ l A B t = 0) : False := by
  obtain ⟨Z,hc,hr⟩ := h.root
  let g := diff a b c d B D
  let f := fun y => g (Z y) y
  have cf : Continuous f := h.diff_c.comp (hc.prodMk continuous_id)
  let P := fun t => bar (extend a b c d A) (l.first t) (l.second t) + ∫ y in (0:ℝ)..l.second t, f y
  let N := fun t => (f (l.second t)-g (l.first t) (l.second t))*(l.V t).2
  have cn : Continuous N :=
    ((cf.comp l.continuous.snd).sub (h.diff_c.comp l.continuous)).mul l.cont.snd
  have hb : ∀ t, l.z t ∈ Box a b c d := fun t => ⟨Ioo_subset_Icc_self (hx t),hy t⟩
  have cp : Continuous (form₀ l A B) :=
    ((h.cA.comp_continuous l.continuous hb).mul l.cont.fst).add
      ((h.cB.comp_continuous l.continuous hb).mul l.cont.snd)
  have hd (t : ℝ) : HasDerivAt P (form₀ l A B t+N t) t := by
    have hp := h.traverse l hx hy t
    apply (hp.add ((Low77.integral_der cf _).comp t (second_der (l.der t)))).congr_deriv
    unfold form₀ N g diff
    rw [show extend a b c d B (l.first t) (l.second t)=B (l.first t) (l.second t) from
      congrArg₂ B (clip_eq (Ioo_subset_Icc_self (hx t))) (clip_eq (hy t))]
    ring
  have hi := cp.intervalIntegrable (μ:=volume) 0 l.T
  have hj := cn.intervalIntegrable (μ:=volume) 0 l.T
  have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.add hj)
  have eq : P l.T = P 0 := by unfold P Loop.first Loop.second;rw [l.ends]
  rw [intervalIntegral.integral_add hi hj,hz,eq,zero_add,sub_self] at htot
  have sign (t : ℝ) (ht : (l.V t).2 ≠ 0) : 0 < (e*s)*N t := by
    have hx' := hx t
    have hy' := hy t
    obtain ⟨_,hp,he⟩ := hv t
    have hz := hr _ hy'
    have hm := h.diff_up hy'
    unfold N
    rw [show ∀ a b : ℝ, (e*s)*(a*b) = (s*a)*(e*b) by intros; ring]
    rcases lt_or_gt_of_ne (mul_ne_zero hn ht) with hn|hn
    · have hj := (hz.right _ (Ioo_subset_Ioc_self hx')).mpr (neg_of_mul_neg_right (he ▸ hn) hp.le)
      apply mul_pos_of_neg_of_neg _ hn
      rw [mul_sub];exact sub_neg.mpr (hm hz.mem (Ioo_subset_Icc_self hx') hj)
    · have hj := (hz.left _ (Ioo_subset_Ico_self hx')).mpr (pos_of_mul_pos_right (he ▸ hn) hp.le)
      apply mul_pos _ hn
      rw [mul_sub];exact sub_pos.mpr (hm (Ioo_subset_Icc_self hx') hz.mem hj)
  have val (t : ℝ) (_ : t ∈ Ioc 0 l.T) : 0 ≤ (e*s)*N t := by
    by_cases ht : (l.V t).2 = 0
    · simp only [N,ht,mul_zero,le_refl]
    · exact (sign t ht).le
  obtain ⟨t,ht,hs⟩ := some_vertical l
  have hg : Continuous (fun t => (e*s)*N t) := continuous_const.mul cn
  have hm := intervalIntegral.integral_pos l.pos hg.continuousOn val ⟨t,ht,sign t hs⟩
  rw [intervalIntegral.integral_const_mul,htot,mul_zero] at hm
  exact lt_irrefl _ hm

theorem avoid (hx : ∀ t, l.first t ∈ Ioo a b) (hy : ∀ t, l.second t ∈ Icc c d)
    (hv : ∀ t, ∃ r : ℝ, 0 < r ∧ (l.V t).2 = r*v (l.first t) (l.second t))
    (hz : ∫ t in (0:ℝ)..l.T, form₀ l A B t = 0) : False :=
  h.avoid_scaled l (e:=1) one_ne_zero hx hy (by simpa only [one_mul] using hv) hz

theorem no_period (l : ChartLoop Γ) (hx : ∀ t, l.x t ∈ Ioo a b) (hy : ∀ t, l.y t ∈ Icc c d)
    (hv : ∀ t, v (l.x t) (l.y t) = l.v t)
    (hz : ∫ t in (0:ℝ)..l.T, form l A B t = 0) : False := by
  refine h.avoid l.toLoop hx hy ?_ hz
  intro t
  refine ⟨1/Clear.L (l.y t)^2,one_div_pos.mpr (sq_pos_of_ne_zero (l.off t)),?_⟩
  change (l.V t).2 = 1/Clear.L (l.y t)^2*v (l.x t) (l.y t)
  rw [hv,l.speed];rfl
end Rule
end Null

end
end Quartic77.Upper
