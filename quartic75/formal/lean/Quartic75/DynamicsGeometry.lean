import Quartic75.Dynamics

/-!
# Geometric tests separating the seven families

Indices 0 through 5 order the lower and upper members of three pairs:
central cut, major and annular. Family 6 consists of full central ovals.
-/

namespace Quartic75.Dynamics

open Set
noncomputable section

/-- Regions 0,1 are central, 2,3 are exterior to the ellipse. Odd
indices indicate the upper half-plane. Only the signs are used. -/
def quadrant (K L : Plane → ℝ) (p : Plane) : ℕ :=
  (if 0 < K p then 0 else 2) + (if 0 < L p then 1 else 0)

def region (i : Fin 7) : ℕ :=
  if i.val < 4 then i.val else if i.val < 6 then i.val - 2 else 1

/-- A major and an annular family on the same side share a marking ray. -/
def sameRay (i j : Fin 7) : Prop := (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5)

private theorem pairs (i j : Fin 7) (hn : i ≠ j) (he : region i = region j) :
    (i = 1 ∧ j = 6) ∨ (j = 1 ∧ i = 6) ∨ sameRay i j ∨ sameRay j i := by
  unfold region at he
  unfold sameRay
  split_ifs at he <;> omega

variable {v : Plane → Plane} {U : Fin 7 → Set ℝ} {P : Fin 7 → ℝ → ℝ}

/-- Pointwise conditions on open-window flights. K and L describe the
ellipse and cut. Along the marking rays s separates the two energy
ranges measured by E, and τ separates the full central ovals from the cut. -/
structure Geometry (B : ∀ i, Band v (U i) (P i)) (K L E : Plane → ℝ) (s τ : ℝ) : Prop where
  side : ∀ i x hx t, t ∈ Ico 0 ((B i).segment x hx).T →
    quadrant K L (((B i).segment x hx).path t) = region i
  cut : ∀ x hx, ∃ t ∈ Ico 0 ((B 1).segment x hx).T, |L (((B 1).segment x hx).path t)| ≤ τ
  full : ∀ x hx t, t ∈ Ico 0 ((B 6).segment x hx).T → τ < |L (((B 6).segment x hx).path t)|
  major : ∀ i, i = 2 ∨ i = 3 → ∀ x ∈ U i, s < E ((B i).line.mark x)
  annulus : ∀ j, j = 4 ∨ j = 5 → ∀ y ∈ U j, E ((B j).line.mark y) < s
  ray : ∀ i j, sameRay i j → ∀ y hy t, t ∈ Ioo 0 ((B j).segment y hy).T →
    ((B j).segment y hy).path t ∉ (B i).line.mark '' U i

namespace Geometry

variable {B : ∀ i, Band v (U i) (P i)} {K L E : Plane → ℝ} {s τ : ℝ}
    (h : Geometry B K L E s τ)

include h

private theorem near_far {x y : ℝ} (hx : x ∈ U 1) (hy : y ∈ U 6) :
    ((B 1).segment x hx).trace ≠ ((B 6).segment y hy).trace := by
  intro he
  obtain ⟨t,ht,hle⟩ := h.cut x hx
  have hp : ((B 1).segment x hx).path t ∈ ((B 6).segment y hy).trace :=
    he ▸ (show _ ∈ ((B 1).segment x hx).trace from ⟨t,ht,rfl⟩)
  obtain ⟨u,hu,hp⟩ := hp
  have hf := h.full y hy u hu
  rw [hp] at hf
  exact hf.not_ge hle

private theorem major_annulus {i j : Fin 7} (hr : sameRay i j)
    {x y : ℝ} (hx : x ∈ U i) (hy : y ∈ U j) (hf : P i x = x) (hg : P j y = y) :
    ((B i).segment x hx).trace ≠ ((B j).segment y hy).trace := by
  intro he
  obtain ⟨t,ht,he'⟩ := he ▸ (B i).mark_mem hx hf
  by_cases h₀ : t = 0
  · have h₁ := h.major i (hr.imp And.left And.left) x hx
    have h₂ := h.annulus j (hr.imp And.right And.right) y hy
    have heq : (B j).line.mark y = (B i).line.mark x := by
      simpa only [h₀, (B j).initial, hg, ite_self] using he'
    rw [heq] at h₂
    exact h₁.asymm h₂
  exact h.ray i j hr y hy t ⟨ht.1.lt_of_ne' h₀,ht.2⟩ ⟨x,hx,he'.symm⟩

/-- Signs separate differing regions. The cut and the common rays resolve
the three ambiguous pairs. No periodic-orbit comparison is an input. -/
theorem separated : Separated B := by
  intro i j hn x hx y hy hf hg he
  have hi := h.side i x hx 0 ⟨le_rfl, ((B i).segment x hx).time_pos⟩
  obtain ⟨u,hu,hp⟩ := he ▸ ((B i).segment x hx).enter
  have hj := h.side j y hy u hu
  rw [hp] at hj
  rcases pairs i j hn (hi.symm.trans hj) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hr | hr
  · exact h.near_far hx hy he
  · exact h.near_far hy hx he.symm
  · exact h.major_annulus hr hx hy hf hg he
  · exact h.major_annulus hr hy hx hg hf he.symm

end Geometry
end
end Quartic75.Dynamics
