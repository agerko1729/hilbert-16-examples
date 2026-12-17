import Quartic75.Exterior
import Quartic75.ChebReturn
import Quartic75.Dynamics
import Quartic75.FieldSmooth

/-!
# From the exterior and full-oval estimates to a cycle count

The seven sections use the same energy parameter. Their allowed
marks form open subsets of the line. The last section is reserved for
the full central ovals. The hypothesis on separation concerns images
of actual ODE traversals in different sections.
-/

namespace Quartic75
open Set
noncomputable section

def windows (m C T a : ℝ) : Fin 7 → Set ℝ :=
  Fin.lastCases
    {x | ∃ k : Fin 16, x ∈ Ioo (Cheb.energy T a (Cheb.left k)) (Cheb.energy T a (Cheb.right k))}
    (fun i ↦ {x | (i,x) ∈ Exterior.band m C T a})

def displacement (σ : ℝ) (P : Fin 7 → ℝ → ℝ) (i : Fin 6) (x : ℝ) : ℝ :=
  (P i.castSucc x - x) / σ

variable {m C T a σ δ : ℝ} {P : Fin 7 → ℝ → ℝ} {I : Fin 6 → ℝ → ℝ}

@[simp] theorem windows_castSucc (i : Fin 6) :
    windows m C T a i.castSucc = {x | (i,x) ∈ Exterior.band m C T a} := by
  simp only [windows, Fin.lastCases_castSucc]

@[simp] theorem windows_last :
    windows m C T a (Fin.last 6) =
      {x | ∃ k : Fin 16, x ∈ Ioo (Cheb.energy T a (Cheb.left k)) (Cheb.energy T a (Cheb.right k))} := by
  simp only [windows, Fin.lastCases_last]

theorem windows_open (he : Exterior.Estimates m C T a δ (displacement σ P) I)
    (i : Fin 7) : IsOpen (windows m C T a i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [windows_last]
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨k,hx⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy ↦ ⟨k,hy⟩)
  | cast i =>
    rw [windows_castSucc]
    exact Exterior.section_open he i

private def Good (m C T a : ℝ) (P : Fin 7 → ℝ → ℝ) (z : Fin 7 × ℝ) : Prop :=
  z.2 ∈ windows m C T a z.1 ∧ P z.1 z.2 = z.2 ∧
    0 < deriv (P z.1) z.2 ∧ deriv (P z.1) z.2 ≠ 1

private theorem exterior_marks (hs : σ ≠ 0)
    (hc : ∀ i x, x ∈ windows m C T a i → ContDiffAt ℝ 1 (P i) x)
    (hpos : ∀ (i : Fin 6) x, x ∈ windows m C T a i.castSucc → 0 < deriv (P i.castSucc) x)
    (he : Exterior.Estimates m C T a δ (displacement σ P) I) :
    ∃ f : Fin 59 → Fin 7 × ℝ, Function.Injective f ∧ ∀ k,
      (f k).1 ≠ Fin.last 6 ∧ Good m C T a P (f k) := by
  obtain ⟨g,hg,hg'⟩ := Exterior.simple_roots he
  let lift : Fin 6 × ℝ → Fin 7 × ℝ := fun z ↦ (z.1.castSucc,z.2)
  have hinj : Function.Injective lift := by
    intro x y h
    obtain ⟨hi,hx⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext (congrArg (fun f : Fin 7 => f.val) hi)) hx
  refine ⟨lift ∘ g,hinj.comp hg,?_⟩
  intro k
  let i := (g k).1
  let x := (g k).2
  obtain ⟨hw,hfix,hder⟩ := hg' k
  have hw' : x ∈ windows m C T a i.castSucc := by
    rw [windows_castSucc]
    exact hw
  have hf : P i.castSucc x = x := sub_eq_zero.mp ((div_eq_zero_iff.mp hfix).resolve_right hs)
  have hd : DifferentiableAt ℝ (P i.castSucc) x := (hc _ _ hw').differentiableAt (by simp)
  have hder' : deriv (displacement σ P i) x = (deriv (P i.castSucc) x - 1) / σ :=
    ((hd.hasDerivAt.sub (hasDerivAt_id x)).div_const σ).deriv
  have hn : deriv (P i.castSucc) x ≠ 1 := by
    intro hi
    apply hder
    rw [hder',hi,sub_self,zero_div]
  exact ⟨Fin.castSucc_ne_last i,hw',hf,hpos i x hw',hn⟩

private theorem full_marks (hu : Cheb.Brackets T a (P (Fin.last 6))) :
    ∃ f : Fin 16 → Fin 7 × ℝ, Function.Injective f ∧ ∀ k,
      (f k).1 = Fin.last 6 ∧ Good m C T a P (f k) := by
  let l := fun k ↦ Cheb.energy T a (Cheb.left k)
  let r := fun k ↦ Cheb.energy T a (Cheb.right k)
  let d := fun x ↦ P (Fin.last 6) x - x
  have hex (k : Fin 16) : ∃ x ∈ Ioo (l k) (r k), d x = 0 := by
    rcases mul_neg_iff.mp (hu.signs k) with h|h
    · exact intermediate_value_Ioo' (hu.ordered k).le (hu.continuous k) ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo (hu.ordered k).le (hu.continuous k) ⟨h.1,h.2⟩
  choose x hx hz using hex
  have hi : StrictMono x := fun j k hjk ↦ (hx j).2.trans ((hu.separated j k hjk).trans (hx k).1)
  refine ⟨fun k ↦ (Fin.last 6,x k),?_,?_⟩
  · intro j k he
    exact hi.injective (Prod.mk.inj he).2
  · intro k
    have hw : x k ∈ windows m C T a (Fin.last 6) := by
      rw [windows_last]
      exact ⟨k,hx k⟩
    exact ⟨rfl,hw,sub_eq_zero.mp (hz k),(hu.multiplier k _ ⟨(hx k).1.le,(hx k).2.le⟩).2⟩

/-- The marked zeros give 75 distinct hyperbolic cycles of the fixed
rational vector field when the return and separation hypotheses hold. -/
theorem count_from_brackets (hs : σ ≠ 0)
    (B : ∀ i, Dynamics.Band field (windows m C T a i) (P i))
    (hsep : Dynamics.Separated B)
    (hc : ∀ i x, x ∈ windows m C T a i → ContDiffAt ℝ 1 (P i) x)
    (hpos : ∀ (i : Fin 6) x, x ∈ windows m C T a i.castSucc → 0 < deriv (P i.castSucc) x)
    (he : Exterior.Estimates m C T a δ (displacement σ P) I)
    (hu : Cheb.Brackets T a (P (Fin.last 6))) :
    (75 : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard := by
  obtain ⟨f,hi,hf⟩ := Exterior.combine
    (P := fun z : Fin 7 × ℝ ↦ z.1 ≠ Fin.last 6 ∧ Good m C T a P z)
    (Q := fun z : Fin 7 × ℝ ↦ z.1 = Fin.last 6 ∧ Good m C T a P z)
    (R := Good m C T a P) (exterior_marks hs hc hpos he) (full_marks hu)
    (fun _ hx hy ↦ hx.1 hy.1) (fun _ hx ↦ hx.2) (fun _ hy ↦ hy.2)
  apply Dynamics.count_n_marks field_lipschitz B f hi _ hsep
  intro k
  obtain ⟨hw,hd,hp,hn⟩ := hf k
  exact ⟨hw,hd,_,(hc _ _ hw).hasStrictDerivAt (by simp),hp,hn⟩

end
end Quartic75
