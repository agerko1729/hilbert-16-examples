import Quartic75.DynamicsReturn

/-!
# Counting cycle images from simple first-return brackets

The input consists of solution segments, transverse sections, return
multipliers and geometric separation data. The theorem constructs the periodic
solutions and proves their hyperbolicity, isolation and distinctness.
-/

namespace Quartic75.Dynamics

open Set Filter
open scoped Topology

noncomputable section

/-- The time parameter is physical time and always increases. A segment
may have its return and launch marks in either order. -/
structure Segment (v : Plane → Plane) where
  T : ℝ
  time_pos : 0 < T
  path : ℝ → Plane
  ode : ∀ t ∈ Icc 0 T, HasDerivAt path (v (path t)) t

variable {v : Plane → Plane}

def Segment.trace (s : Segment v) : Set Plane := s.path '' Ico 0 s.T

theorem Segment.enter (s : Segment v) : s.path 0 ∈ s.trace :=
  ⟨0, ⟨le_rfl, s.time_pos⟩, rfl⟩

theorem Segment.periodic (s : Segment v) (he : s.path s.T = s.path 0)
    (hreg : v (s.path 0) ≠ 0) : PeriodicOrbit v s.trace := by
  obtain ⟨g,hg,hp,ha,hr⟩ := extend_closed s.time_pos he s.ode
  refine ⟨g, hg, ?_, ⟨s.T, s.time_pos, hp⟩, hr⟩
  by_contra! heq
  have hc : g = fun _ ↦ s.path 0 := funext fun t ↦
    (heq t 0).trans (ha (left_mem_Icc.mpr s.time_pos.le))
  have h₀ := hg 0
  rw [hc] at h₀
  exact hreg (h₀.unique (hasDerivAt_const _ _))

/-- A family of first returns in one coordinate chart. The open set U
may consist of several disjoint intervals. Near any fixed point where P
is continuous the return is again in U. -/
structure Band (v : Plane → Plane) (U : Set ℝ) (P : ℝ → ℝ) where
  line : Line
  backward : Bool
  segment : ∀ x ∈ U, Segment v
  initial : ∀ x hx, (segment x hx).path 0 = line.mark (if backward then P x else x)
  terminal : ∀ x hx, (segment x hx).path (segment x hx).T =
    line.mark (if backward then x else P x)
  avoids : ∀ x hx t, t ∈ Ioo 0 (segment x hx).T → (segment x hx).path t ∉ line.mark '' U
  isOpen : IsOpen U
  injective : InjOn line.param U
  regular : ContDiffOn ℝ 1 line.param U
  transverse : ∀ x ∈ U, deriv line.param x ≠ 0 ∧ wedge (v (line.mark x)) line.dir ≠ 0

namespace Band

variable {U : Set ℝ} {P : ℝ → ℝ} (B : Band v U P)

theorem hit {x : ℝ} (hx : x ∈ U) :
    FirstHit v (B.line.mark '' U)
      (B.line.mark (if B.backward then P x else x))
      (B.line.mark (if B.backward then x else P x)) := by
  let s := B.segment x hx
  exact ⟨s.T, s.time_pos, s.path, B.initial x hx, B.terminal x hx, s.ode, B.avoids x hx⟩

theorem forward {r d : ℝ} (hr : r ∈ U) (hf : P r = r)
    (hd : HasStrictDerivAt P d r) (hpos : 0 < d) (hne : d ≠ 1)
    {Γ : Set Plane} (hm : B.line.mark r ∈ Γ) : HasHyperbolicReturn v Γ := by
  obtain ⟨a,b,hr',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.isOpen.mem_nhds hr)
  let R := fun x y ↦ x ∈ Ioo a b ∧ y ∈ Ioo a b ∧
    FirstHit v (B.line.mark '' Ioo a b) (B.line.mark x) (B.line.mark y)
  have hx : ∀ᶠ x in 𝓝 r, x ∈ Ioo a b := isOpen_Ioo.mem_nhds hr'
  have hy : ∀ᶠ x in 𝓝 r, P x ∈ Ioo a b :=
    hd.hasDerivAt.continuousAt.preimage_mem_nhds (by rw [hf]; exact hx)
  obtain ⟨hu,ht⟩ := B.transverse r hr
  by_cases h : B.backward = true
  · have hh : ∀ᶠ x in 𝓝 r, R (P x) x := by
      filter_upwards [hx, hy] with x hx' hy'
      exact ⟨hy', hx', by simpa [h] using (B.hit (hs hx')).mono (image_mono hs)⟩
    obtain ⟨Q,hQ,hdQ,hRQ⟩ := inverse_germ (R := fun x y ↦ R y x) hf hd hpos.ne' hh
    exact ⟨B.line, a, b, r, Q, d⁻¹, hr', B.injective.mono hs, B.regular.mono hs,
      hu, ht, hm, hQ, hdQ, inv_pos.mpr hpos, by simpa using hne, hRQ⟩
  have hh : ∀ᶠ x in 𝓝 r, R x (P x) := by
    filter_upwards [hx, hy] with x hx' hy'
    exact ⟨hx', hy', by simpa [h] using (B.hit (hs hx')).mono (image_mono hs)⟩
  exact ⟨B.line, a, b, r, P, d, hr', B.injective.mono hs, B.regular.mono hs,
    hu, ht, hm, hf, hd, hpos, hne, hh⟩

/-- At a fixed point the segment covers a genuine isolated periodic orbit. -/
theorem cycle (hv : LocallyLipschitz v) {r d : ℝ} (hr : r ∈ U) (hf : P r = r)
    (hd : HasStrictDerivAt P d r) (hpos : 0 < d) (hne : d ≠ 1) :
    (B.segment r hr).trace ∈ hyperbolicCycles v := by
  let s := B.segment r hr
  have ha : s.path 0 = B.line.mark r := by simpa [hf] using B.initial r hr
  have hb : s.path s.T = B.line.mark r := by simpa [hf] using B.terminal r hr
  have hn : v (s.path 0) ≠ 0 := by
    rw [ha]
    intro he
    exact (B.transverse r hr).2 (by simp [wedge, he])
  have ho := s.periodic (hb.trans ha.symm) hn
  have hret := B.forward hr hf hd hpos hne (ha ▸ s.enter)
  exact ⟨hret.isolated hv ho, hret⟩

theorem mark_mem {x : ℝ} (hx : x ∈ U) (hf : P x = x) :
    B.line.mark x ∈ (B.segment x hx).trace := by
  simpa [B.initial, hf] using (B.segment x hx).enter

/-- Inside one family the first-hit condition excludes a second mark. -/
theorem mark_unique {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hf : P x = x)
    (hm : B.line.mark y ∈ (B.segment x hx).trace) : x = y := by
  obtain ⟨t,ht,he⟩ := hm
  have h₀ : t = 0 := by
    by_contra hn
    exact B.avoids x hx t ⟨ht.1.lt_of_ne' hn,ht.2⟩ ⟨y,hy,he.symm⟩
  have he' : B.line.mark x = B.line.mark y := by simpa [h₀,B.initial,hf] using he
  have hd := B.line.dir_ne (B.transverse x hx).2
  exact B.injective hx hy (by simpa only [B.line.coord_mark hd] using congrArg B.line.coord he')

end Band

variable {ι : Type*} {U : ι → Set ℝ} {P : ι → ℝ → ℝ}

/-- Images of closed traversals in *different* families are distinct.
Typical geometric tests show one path enters a region the other misses. -/
def Separated (B : ∀ i, Band v (U i) (P i)) : Prop :=
  ∀ i j, i ≠ j → ∀ x (hx : x ∈ U i) y (hy : y ∈ U j), P i x = x → P j y = y →
    ((B i).segment x hx).trace ≠ ((B j).segment y hy).trace

/-- Count sets in the plane, so there is no multiplicity from time shifts,
multiple section crossings or reversed shooting. -/
theorem count_marks (hv : LocallyLipschitz v) (B : ∀ i, Band v (U i) (P i))
    (M : Set (ι × ℝ))
    (hM : ∀ p ∈ M, p.2 ∈ U p.1 ∧ P p.1 p.2 = p.2 ∧
      ∃ d : ℝ, HasStrictDerivAt (P p.1) d p.2 ∧ 0 < d ∧ d ≠ 1)
    (hsep : Separated B) : M.encard ≤ (hyperbolicCycles v).encard := by
  let f := fun p : M ↦ ((B p.val.1).segment p.val.2 (hM p.val p.property).1).trace
  have hinj : Function.Injective f := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ he
    obtain ⟨hx',hf,_⟩ := hM (i,x) hx
    obtain ⟨hy',hg,_⟩ := hM (j,y) hy
    change ((B i).segment x hx').trace = ((B j).segment y hy').trace at he
    have hij : i = j := by
      by_contra hn
      exact hsep i j hn x hx' y hy' hf hg he
    subst j
    have hxy : x = y := (B i).mark_unique hx' hy' hf (he.symm ▸ (B i).mark_mem hy' hg)
    subst y
    rfl
  have hs : range f ⊆ hyperbolicCycles v := by
    rintro _ ⟨⟨⟨i,x⟩,hx⟩,rfl⟩
    obtain ⟨hx',hf,d,hd,hp,hn⟩ := hM (i,x) hx
    exact (B i).cycle hv hx' hf hd hp hn
  exact hinj.encard_range.trans (encard_le_encard hs)

theorem count_n_marks {n : ℕ} (hv : LocallyLipschitz v) (B : ∀ i, Band v (U i) (P i))
    (f : Fin n → ι × ℝ) (hinj : Function.Injective f)
    (hM : ∀ k, (f k).2 ∈ U (f k).1 ∧ P (f k).1 (f k).2 = (f k).2 ∧
      ∃ d : ℝ, HasStrictDerivAt (P (f k).1) d (f k).2 ∧ 0 < d ∧ d ≠ 1)
    (hsep : Separated B) : (n : ℕ∞) ≤ (hyperbolicCycles v).encard := by
  have h := count_marks hv B (range f) (by rintro _ ⟨k,rfl⟩; exact hM k) hsep
  simpa using hinj.encard_range.trans h

end
end Quartic75.Dynamics
