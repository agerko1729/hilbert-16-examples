import Quartic75.DynamicsNear

/-!
# A transverse return with multiplier different from one isolates the orbit

The inverse function theorem turns backward sections into forward Poincaré
maps. For isolation we use whichever direction shortens the distance to
the fixed point. We minimize this distance over the intersections with a
competing orbit, as in `FourCyclesLean/FourCycles/CycleIsolation.lean`.
-/

namespace Quartic75.Dynamics

open Set Filter
open scoped Topology

noncomputable section

variable {v : Plane → Plane}

/-- A transverse, regularly parametrized section and the germ of a forward
first return. The positive multiplier differs from one. -/
def HasHyperbolicReturn (v : Plane → Plane) (Γ : Set Plane) : Prop :=
  ∃ (L : Line) (a b r : ℝ) (P : ℝ → ℝ) (d : ℝ),
    r ∈ Ioo a b ∧ InjOn L.param (Ioo a b) ∧ ContDiffOn ℝ 1 L.param (Ioo a b) ∧
    deriv L.param r ≠ 0 ∧ wedge (v (L.mark r)) L.dir ≠ 0 ∧ L.mark r ∈ Γ ∧
    P r = r ∧ HasStrictDerivAt P d r ∧ 0 < d ∧ d ≠ 1 ∧
    ∀ᶠ x in 𝓝 r, x ∈ Ioo a b ∧ P x ∈ Ioo a b ∧
      FirstHit v (L.mark '' Ioo a b) (L.mark x) (L.mark (P x))

def hyperbolicCycles (v : Plane → Plane) : Set (Set Plane) :=
  {Γ | Γ ∈ cycles v ∧ HasHyperbolicReturn v Γ}

variable {r d : ℝ} {P : ℝ → ℝ}

/-- Invert the return germ while reversing the ordered endpoint relation. -/
theorem inverse_germ {R : ℝ → ℝ → Prop} (hf : P r = r)
    (hd : HasStrictDerivAt P d r) (hne : d ≠ 0) (hR : ∀ᶠ x in 𝓝 r, R x (P x)) :
    ∃ Q : ℝ → ℝ, Q r = r ∧ HasStrictDerivAt Q d⁻¹ r ∧ ∀ᶠ x in 𝓝 r, R (Q x) x := by
  let Q := hd.localInverse P d r hne
  have hfix : Q r = r := by
    have h : Q (P r) = r := (hd.eventually_left_inverse hne).self_of_nhds
    rwa [hf] at h
  have hder : HasStrictDerivAt Q d⁻¹ r := by
    have h : HasStrictDerivAt Q d⁻¹ (P r) := hd.to_localInverse hne
    rwa [hf] at h
  have hinv : ∀ᶠ x in 𝓝 r, P (Q x) = x := by
    have h : ∀ᶠ x in 𝓝 (P r), P (Q x) = x := hd.eventually_right_inverse hne
    rwa [hf] at h
  refine ⟨Q, hfix, hder, ?_⟩
  have ht : Tendsto Q (𝓝 r) (𝓝 r) := by
    simpa only [ContinuousAt, hfix] using hder.hasDerivAt.continuousAt
  filter_upwards [hinv, ht.eventually hR] with x hx hy
  rwa [hx] at hy

private theorem shortens (hf : P r = r) (hd : HasDerivAt P d r)
    (hpos : 0 < d) (hlt : d < 1) :
    ∀ᶠ x in 𝓝 r, x ≠ r → |P x - r| < |x - r| := by
  have h := hd.isLittleO.bound (show 0 < (1-d)/2 by linarith)
  filter_upwards [h] with x hx hne
  simp only [Real.norm_eq_abs, hf, smul_eq_mul] at hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  calc
    |P x - r| = |(P x - r - (x-r)*d) + (x-r)*d| := by rw [sub_add_cancel]
    _ ≤ |P x - r - (x-r)*d| + |(x-r)*d| := abs_add_le _ _
    _ ≤ (1-d)/2 * |x-r| + |x-r| * d := by rw [abs_mul, abs_of_pos hpos]; gcongr
    _ < |x-r| := by nlinarith

/- Each nearby marked point distinct from the fixed point has a closer
representative on the same orbit, either via P or via its local inverse. -/
private theorem closer {L : Line} {S : Set Plane}
    (hv : LocallyLipschitz v) (hf : P r = r) (hd : HasStrictDerivAt P d r)
    (hp : 0 < d) (hn : d ≠ 1)
    (hR : ∀ᶠ x in 𝓝 r, FirstHit v S (L.mark x) (L.mark (P x))) :
    ∀ᶠ x in 𝓝 r, x ≠ r → ∀ Γ, PeriodicOrbit v Γ → L.mark x ∈ Γ →
      ∃ y : ℝ, |y-r| < |x-r| ∧ L.mark y ∈ Γ := by
  rcases lt_or_gt_of_ne hn with hl | hl
  · filter_upwards [hR, shortens hf hd.hasDerivAt hp hl] with x hx hs hne Γ hΓ hm
    exact ⟨P x, hs hne, (hx.mem_iff hv hΓ).mp hm⟩
  obtain ⟨Q,hQ,hdQ,hRQ⟩ := inverse_germ (R := fun x y ↦ FirstHit v S (L.mark x) (L.mark y))
    hf hd hp.ne' hR
  have hi : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  filter_upwards [hRQ, shortens hQ hdQ.hasDerivAt (inv_pos.mpr hp) hi]
    with x hx hs hne Γ hΓ hm
  exact ⟨Q x, hs hne, (hx.mem_iff hv hΓ).mpr hm⟩

/-- Isolation is deduced from the transverse return. An open neighbourhood
of the *whole* orbit meets no different periodic orbit of the field. -/
theorem HasHyperbolicReturn.isolated {Γ : Set Plane} (hv : LocallyLipschitz v)
    (hΓ : PeriodicOrbit v Γ) (h : HasHyperbolicReturn v Γ) : Γ ∈ cycles v := by
  obtain ⟨L,a,b,r,P,d,hr,_,hc,hreg,ht,hm,hf,hd,hp,hn,hR⟩ := h
  have hpar := (hc.contDiffAt (isOpen_Ioo.mem_nhds hr)).hasStrictDerivAt (by simp)
  have hs := closer hv hf hd hp hn (hR.mono fun x hx ↦ hx.2.2)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hr) hs)
  let B := Icc (r-ε/2) (r+ε/2)
  have hB (x : ℝ) : x ∈ B ↔ |x-r| ≤ ε/2 := by
    simp only [B, mem_Icc, abs_le]; constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hb : B ⊆ Metric.ball r ε := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq]
    exact ((hB x).mp hx).trans_lt (half_lt_self hε)
  obtain ⟨U,ho,hu,he⟩ := crossing_open hv hΓ hm
    (show r ∈ Ioo (r-ε/2) (r+ε/2) by constructor <;> linarith) ht hpar hreg
  refine ⟨hΓ, U, ho, hu, ?_⟩
  intro Γ' hΓ' hn'
  obtain ⟨p,hp',x,hx,hxe⟩ := he Γ' hΓ' hn'
  let C := B ∩ L.mark ⁻¹' Γ'
  have hne : C.Nonempty := ⟨x, Ioo_subset_Icc_self hx, show L.mark x ∈ Γ' by rwa [hxe]⟩
  have hcont := L.continuousOn_mark (hc.continuousOn.mono
    (show B ⊆ Ioo a b from fun _ hx ↦ (hh (hb hx)).1))
  have hcmp : IsCompact C := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hΓ'.isCompact.isClosed) inter_subset_left
  obtain ⟨y,⟨hy,hy'⟩,hmin⟩ := hcmp.exists_isMinOn hne
    (show ContinuousOn (fun y : ℝ ↦ |y-r|) C from (continuous_id.sub continuous_const).abs.continuousOn)
  have heq : y = r := by
    by_contra hne
    obtain ⟨z,hz,hz'⟩ := (hh (hb hy)).2 hne Γ' hΓ' hy'
    have hmem : z ∈ C := ⟨(hB z).mpr (hz.le.trans ((hB y).mp hy)), hz'⟩
    exact hz.not_ge (hmin hmem)
  subst y
  exact hΓ'.eq_of_mem hv hΓ hy' hm

end
end Quartic75.Dynamics
