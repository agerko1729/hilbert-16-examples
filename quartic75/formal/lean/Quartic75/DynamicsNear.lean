import Quartic75.DynamicsSegment
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp

/-!
# Neighbouring periodic trajectories meet a short transversal

Only already existing complete solutions enter the comparison. Grönwall's
estimate up to the first exit from a compact tube suffices for continuous
dependence. No global completeness hypothesis on the vector field is used.
-/

namespace Quartic75.Dynamics

open Set Filter Metric
open scoped Topology

noncomputable section

variable {v : Plane → Plane}

theorem Solution.continuous {z : ℝ → Plane} (hz : Solution v z) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt

/-- A single neighbourhood controls every solution uniformly over a finite
time interval. A local Lipschitz bound on a compact thickening suffices. -/
theorem Solution.stability {z : ℝ → Plane} (hz : Solution v z)
    (hv : LocallyLipschitz v) (T : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in 𝓝 (z 0), ∀ g : ℝ → Plane, Solution v g → g 0 = x →
      ∀ t ∈ Icc 0 T, dist (g t) (z t) < e := by
  let Z := z '' Icc 0 T
  have hc : IsCompact Z := isCompact_Icc.image hz.continuous
  obtain ⟨ρ, hρ, hK⟩ := hc.exists_isCompact_cthickening
  let U := cthickening ρ Z
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hv.locallyLipschitzOn
  let b := min e ρ
  have hb : 0 < b := lt_min he hρ
  have hb' : b ≤ e := min_le_left _ _
  have hb'' : b ≤ ρ := min_le_right _ _
  let d := b / Real.exp (K * T)
  have hd : 0 < d := div_pos hb (Real.exp_pos _)
  filter_upwards [ball_mem_nhds _ hd] with x hx g hg hg₀ t ht
  have hx' : dist (g 0) (z 0) * Real.exp (K * T) < b :=
    (lt_div_iff₀ (Real.exp_pos _)).mp (show dist (g 0) (z 0) < d from hg₀ ▸ hx)
  by_contra! hfar
  let W := {s : ℝ | b ≤ dist (g s) (z s)}
  have hW : IsClosed W := isClosed_le continuous_const (hg.continuous.dist hz.continuous)
  have hw : (Icc 0 T ∩ W).Nonempty := ⟨t, ht, hb'.trans hfar⟩
  obtain ⟨u, ⟨hu, hu'⟩, hfirst⟩ := (isCompact_Icc.inter_right hW).exists_isLeast hw
  have has_z (s) (hs : s ∈ Ico 0 u) : z s ∈ Z := ⟨s, ⟨hs.1, hs.2.le.trans hu.2⟩, rfl⟩
  have hs_z (s) (hs : s ∈ Ico 0 u) : z s ∈ U :=
    mem_cthickening_of_dist_le _ _ _ _ (has_z s hs) (by simpa using hρ.le)
  have hs_g (s) (hs : s ∈ Ico 0 u) : g s ∈ U := by
    have hnear : dist (g s) (z s) < b := by
      by_contra! h
      exact hs.2.not_ge (hfirst ⟨⟨hs.1, hs.2.le.trans hu.2⟩, h⟩)
    exact mem_cthickening_of_dist_le _ _ _ _ (has_z s hs) (hnear.le.trans hb'')
  have est := dist_le_of_trajectories_ODE_of_mem (v := fun _ => v) (s := fun _ => U)
    (fun _ _ => hK) hg.continuous.continuousOn (fun t _ ↦ (hg t).hasDerivWithinAt) hs_g
    hz.continuous.continuousOn (fun t _ ↦ (hz t).hasDerivWithinAt) hs_z le_rfl
    u (right_mem_Icc.mpr hu.1)
  have hexp : Real.exp (K * (u - 0)) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa using hu.2) K.coe_nonneg)
  exact (lt_of_le_of_lt (est.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)) hx').not_ge hu'

/-- Oriented area of two vectors. -/
def wedge (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

/-- A section on a straight line, with a possibly nonlinear coordinate. -/
structure Line where
  origin : Plane
  dir : Plane
  param : ℝ → ℝ

namespace Line

variable (L : Line)

def mark (t : ℝ) : Plane := L.origin + L.param t • L.dir
def height (p : Plane) : ℝ := wedge (p - L.origin) L.dir
def coord (p : Plane) : ℝ :=
  if L.dir.1 = 0 then (p.2 - L.origin.2) / L.dir.2
  else (p.1 - L.origin.1) / L.dir.1

theorem height_mark (x : ℝ) : L.height (L.mark x) = 0 := by
  simp [height, mark, wedge]
  ring

theorem dir_ne {w : Plane} (h : wedge w L.dir ≠ 0) : L.dir ≠ 0 :=
  fun e => h (by simp [wedge, e])

theorem coord_mark (hd : L.dir ≠ 0) (x : ℝ) : L.coord (L.mark x) = L.param x := by
  by_cases hu : L.dir.1 = 0
  · have hv : L.dir.2 ≠ 0 := fun e => hd (Prod.ext hu e)
    simp [coord, mark, hu, hv]
  · simp [coord, mark, hu]

theorem eq_mark (hd : L.dir ≠ 0) {p : Plane} (hp : L.height p = 0)
    {x : ℝ} (hx : L.param x = L.coord p) : L.mark x = p := by
  unfold mark
  rw [hx]
  change (p.1 - L.origin.1) * L.dir.2 - (p.2 - L.origin.2) * L.dir.1 = 0 at hp
  by_cases hu : L.dir.1 = 0
  · have hv : L.dir.2 ≠ 0 := fun e => hd (Prod.ext hu e)
    simp only [hu, mul_zero, sub_zero] at hp
    have ex := (mul_eq_zero.mp hp).resolve_right hv
    apply Prod.ext
    · simp [coord, hu, sub_eq_zero.mp ex]
    · simp [coord, hu, hv]
  · apply Prod.ext
    · simp [coord, hu]
    change L.origin.2 + L.coord p * L.dir.2 = p.2
    rw [coord, if_neg hu]
    field_simp
    linarith

theorem continuous_coord : Continuous L.coord := by
  unfold coord
  split <;> fun_prop

theorem continuous_height : Continuous L.height := by
  unfold height wedge
  fun_prop

theorem height_deriv {z : ℝ → Plane} {z' : Plane} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t ↦ L.height (z t)) (wedge z' L.dir) t := by
  have h₁ : HasDerivAt (fun t ↦ (z t).1) z'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hz
  have h₂ : HasDerivAt (fun t ↦ (z t).2) z'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hz
  exact ((h₁.sub_const _).mul_const _).sub ((h₂.sub_const _).mul_const _)

theorem continuousOn_mark {U : Set ℝ} (h : ContinuousOn L.param U) :
    ContinuousOn L.mark U := continuousOn_const.add (h.smul continuousOn_const)

end Line

/-- Every already periodic solution passing sufficiently close to a given
one also crosses any small marked interval about the transverse intersection. -/
private theorem close_cross {L : Line} {a b r T : ℝ} (hT : 0 < T)
    {z : ℝ → Plane} (hz : Solution v z) (hv : LocallyLipschitz v)
    (hr : r ∈ Ioo a b) (he : z T = L.mark r)
    (hcross : wedge (v (L.mark r)) L.dir ≠ 0)
    (hpar : HasStrictDerivAt L.param (deriv L.param r) r) (hreg : deriv L.param r ≠ 0) :
    ∀ᶠ x in 𝓝 (z 0), ∀ Γ, PeriodicOrbit v Γ → x ∈ Γ →
      (Γ ∩ L.mark '' Ioo a b).Nonempty := by
  have hd := L.dir_ne hcross
  have hnear : L.param '' Ioo a b ∈ 𝓝 (L.coord (z T)) := by
    rw [he, L.coord_mark hd, ← hpar.map_nhds_eq hreg]
    exact mem_map.mpr (mem_of_superset (isOpen_Ioo.mem_nhds hr) (subset_preimage_image _ _))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (L.continuous_coord.continuousAt.preimage_mem_nhds hnear)
  have hint : ∀ᶠ t in 𝓝 T, 0 < t ∧ dist (z t) (z T) < ρ / 2 :=
    inter_mem (Ioi_mem_nhds hT) (hz.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hρ)))
  obtain ⟨l,u,htu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hint
  let H := fun t ↦ L.height (z t)
  have H₀ : H T = 0 := by dsimp [H]; rw [he, L.height_mark]
  have derivH : HasDerivAt H (wedge (v (L.mark r)) L.dir) T := by
    rw [← he]
    exact L.height_deriv (hz T)
  obtain ⟨s,hs,hneg⟩ : ∃ t ∈ Ioo l u, H t < 0 := by
    by_contra! h
    have hmin : IsLocalMin H T := by
      filter_upwards [isOpen_Ioo.mem_nhds htu] with x hx
      rw [H₀]; exact h x hx
    exact hcross (hmin.hasDerivAt_eq_zero derivH)
  obtain ⟨t,ht,hpos⟩ : ∃ t ∈ Ioo l u, 0 < H t := by
    by_contra! h
    have hmax : IsLocalMax H T := by
      filter_upwards [isOpen_Ioo.mem_nhds htu] with x hx
      rw [H₀]; exact h x hx
    exact hcross (hmax.hasDerivAt_eq_zero derivH)
  obtain ⟨e₁,h₁,he₁⟩ := Metric.mem_nhds_iff.mp
    (L.continuous_height.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg))
  obtain ⟨e₂,h₂,he₂⟩ := Metric.mem_nhds_iff.mp
    (L.continuous_height.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
  let e := min (ρ/2) (min e₁ e₂)
  have epos : 0 < e := lt_min (half_pos hρ) (lt_min h₁ h₂)
  filter_upwards [hz.stability hv u epos] with p hp Γ hΓ hx
  obtain ⟨g,hg,_,_,rfl⟩ := hΓ
  obtain ⟨k,hk⟩ := hx
  let w := fun s ↦ g (s+k)
  have hw : Solution v w := hg.shift k
  have close (s : ℝ) (hs : s ∈ Ioo l u) : dist (w s) (z s) < e :=
    hp w hw (by simpa [w] using hk) s ⟨(hu hs).1.le, hs.2.le⟩
  have neg' : L.height (w s) < 0 :=
    he₁ ((close s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have pos' : 0 < L.height (w t) :=
    he₂ ((close t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨i,hi,hzero⟩ := isPreconnected_Ioo.intermediate_value hs ht
    (L.continuous_height.comp hw.continuous).continuousOn (show 0 ∈ Icc _ _ from ⟨neg'.le, pos'.le⟩)
  have inBall : w i ∈ ball (z T) ρ := by
    have h₁ : dist (w i) (z i) < ρ/2 := (close i hi).trans_le (min_le_left _ _)
    have h₂ := (hu hi).2
    exact lt_of_le_of_lt (dist_triangle _ (z i) _) (by linarith)
  obtain ⟨y,hy,hy'⟩ := hball inBall
  exact ⟨w i, mem_range_self (i+k), y, hy, L.eq_mark hd hzero hy'⟩

/-- A neighbourhood of the entire orbit forces an intersection with the
specified section on any periodic orbit meeting the neighbourhood. -/
theorem crossing_open {L : Line} {a b r : ℝ} {Γ : Set Plane}
    (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ) (hm : L.mark r ∈ Γ)
    (hr : r ∈ Ioo a b) (hcross : wedge (v (L.mark r)) L.dir ≠ 0)
    (hpar : HasStrictDerivAt L.param (deriv L.param r) r) (hreg : deriv L.param r ≠ 0) :
    ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧ ∀ Γ', PeriodicOrbit v Γ' → (Γ' ∩ U).Nonempty →
      (Γ' ∩ L.mark '' Ioo a b).Nonempty := by
  let U := {p : Plane | ∀ Γ', PeriodicOrbit v Γ' → p ∈ Γ' → (Γ' ∩ L.mark '' Ioo a b).Nonempty}
  refine ⟨interior U, isOpen_interior, ?_, ?_⟩
  · obtain ⟨z,hz,_,⟨T,hT,hp⟩,rfl⟩ := hΓ
    rintro _ ⟨s,rfl⟩
    rw [← hp.image_Ioc hT s] at hm
    obtain ⟨t,ht,hy⟩ := hm
    have he : z (t-s+s) = L.mark r := by simpa using hy
    have hc := close_cross (sub_pos.mpr ht.1) (hz.shift s) hv hr he hcross hpar hreg
    rw [mem_interior_iff_mem_nhds]
    simpa only [zero_add] using hc
  rintro Γ' hΓ' ⟨p,hp,hU⟩
  exact interior_subset hU Γ' hΓ' hp

end
end Quartic75.Dynamics
