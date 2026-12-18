import Quartic77.ModelReturn
import Quartic77.Model.Checks
import Quartic77.Rows

/-!
# The 40 checked polynomial windows and the other 37 return windows

Clipped sections may be labelled by energy or deficit. The scales
for the two clipped tests have magnitudes λ² and λ. The proof sorts
the endpoints, and separates the two clipped groups by distance
λ / 4 from contact. All eleven macro intervals on the same section
must stay at distance at least λ from contact.
-/

namespace Quartic77.Count
open Set Quartic77.Return Quartic75.Dynamics
noncomputable section

structure Probes (n : ℕ) (B : ℝ → ℝ) where
  probe : Fin n → Tangency.Window
  test : ∀ i, Tangency.Tests (probe i) B
  nonneg : ∀ i, 0 ≤ (probe i).left
  ordered : ∀ i j, i < j → (probe i).right ≤ (probe j).left

namespace Probes

def ordinary {D C : ℝ} (h : Tangency.Range D C) : Probes 20 (Tangency.ordinary D) :=
  ⟨Tangency.ordinaryWindow, fun i => Tangency.ordinary_tests i h.dl,
    fun i => (by linarith only [(Tangency.ordinary_domain i).1]),
    fun _ _ hij => (Tangency.ordinary_separated hij).le⟩

def inner {D C : ℝ} (h : Tangency.Range D C) : Probes 9 (Tangency.inner D) :=
  ⟨Tangency.innerWindow, fun i => Tangency.inner_tests i h.dl,
    fun i => (by linarith only [(Tangency.inner_domain i).1]),
    fun _ _ hij => (Tangency.inner_separated hij).le⟩

def outer {D C : ℝ} (h : Tangency.Range D C) : Probes 1 (Tangency.outer D C) :=
  ⟨fun _ => Tangency.outerWindow, fun _ => Tangency.outer_tests h,
    fun _ => (by rw [Tangency.outer_endpoints.1]; norm_num),
    fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩

variable {n : ℕ} {B : ℝ → ℝ}

/-- Independent scalar estimates on the original return. They can
all use the same scale, even for a decreasing energy label. -/
structure Estimate (S : Probes n B) (U : Set ℝ) (P : ℝ → ℝ) (T k : ℝ) where
  c : ℝ
  measure : ℝ → ℝ → ℝ
  nonzero : c ≠ 0
  regular : k ≠ 0
  at_one : ∀ x, measure x 1 = 0
  continuous : ContinuousOn P U
  domain : ∀ i x, x ∈ Icc (S.probe i).left (S.probe i).right → quadratic T k x ∈ U
  value : ∀ i x, x ∈ Icc (S.probe i).left (S.probe i).right →
    |displacement (quadratic T k) P x / c - B x| ≤ (S.probe i).tol
  slope : ∀ i x, x ∈ Ioo (S.probe i).left (S.probe i).right →
    P (quadratic T k x) = quadratic T k x →
      ∃ d, HasStrictDerivAt P d (quadratic T k x) ∧ 0 < d ∧
        |measure x d - deriv B x| ≤ (S.probe i).tol

namespace Estimate

variable {S : Probes n B} {U : Set ℝ} {P : ℝ → ℝ} {T k : ℝ}
  (a : S.Estimate U P T k)

def window (i : Fin n) := (S.test i).levels (S.nonneg i) T a.regular

theorem cover (i : Fin n) {F : ℝ} (hf : F ∈ (a.window i).closed) :
    ∃ x ∈ Icc (S.probe i).left (S.probe i).right, quadratic T k x = F :=
  Return.Window.levels_closed (quadratic_ne T a.regular (w := (S.test i).bracket) (S.nonneg i))
    (quadratic_continuous T k).continuousOn hf

theorem subset (i : Fin n) : (a.window i).closed ⊆ U := by
  intro F hf
  obtain ⟨x,hx,rfl⟩ := a.cover i hf
  exact a.domain i x hx

def row : Row U P n := by
  refine ⟨a.window, fun i _ hx => a.subset i ⟨hx.1.le,hx.2.le⟩, ?_, ?_⟩
  · have h (i j : Fin n) (hij : i < j) :
        Disjoint (a.window i).inside (a.window j).inside :=
      (S.test i).quadratic_disjoint (S.test j) (S.nonneg i) (S.nonneg j) T a.regular
        (S.ordered i j hij)
    intro i j hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact h i j hl
    · exact (h j i hl).symm
  · intro i
    exact (S.test i).quadratic_crossing (S.nonneg i) T a.regular a.nonzero
      (a.continuous.mono (a.subset i)) (a.value i) (fun x _ => a.at_one x) (a.slope i)

theorem distance (i : Fin n) {F : ℝ} (hf : F ∈ (a.row.window i).inside) :
    ∃ x ∈ Icc (S.probe i).left (S.probe i).right, |F - T| = |k| * x^2 := by
  obtain ⟨x,hx,rfl⟩ := a.cover i ⟨hf.1.le,hf.2.le⟩
  exact ⟨x,hx,by rw [quadratic,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg x)]⟩

end Estimate
end Probes

/-- Estimates for one side of the line. All parameters may be
independent of the description of the other side. -/
structure Central (U : Set ℝ) (P : ℝ → ℝ) where
  T : ℝ
  q : ℝ
  scale_pos : 0 < q
  scale_small : q ≤ 1/100
  k : ℝ
  l : ℝ
  first : |k| = q^2
  second : |l| = q
  D : ℝ
  C : ℝ
  range : Tangency.Range D C
  inner : (Probes.inner range).Estimate U P T k
  outer : (Probes.outer range).Estimate U P T l
  far : Row U P 11
  distance : ∀ i F, F ∈ (far.window i).inside → q ≤ |F-T|

namespace Central
variable {U : Set ℝ} {P : ℝ → ℝ} (a : Central U P)

theorem near (i : Fin 9) {F : ℝ} (hf : F ∈ (a.inner.row.window i).inside) :
    |F-a.T| < a.q/4 := by
  obtain ⟨x,hx,he⟩ := a.inner.distance i hf
  have h₁ := ((Probes.inner a.range).nonneg i).trans hx.1
  have h₂ := hx.2.trans (Tangency.inner_domain i).2.le
  rw [he,a.first]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg a.q)
  have h₄ := mul_le_mul_of_nonneg_left a.scale_small a.scale_pos.le
  linarith only [h₃,h₄,a.scale_pos]

theorem middle (i : Fin 1) {F : ℝ} (hf : F ∈ (a.outer.row.window i).inside) :
    a.q/4 < |F-a.T| ∧ |F-a.T| < a.q := by
  obtain ⟨x,hx,he⟩ := a.outer.distance i hf
  change Tangency.outerWindow.left ≤ x ∧ x ≤ Tangency.outerWindow.right at hx
  rw [Tangency.outer_endpoints.1,Tangency.outer_endpoints.2.1] at hx
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 89/100) hx.1 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hx.1] : 0 ≤ x) hx.2 2
  rw [he,a.second]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ a.scale_pos.le,
    mul_le_mul_of_nonneg_left h₂ a.scale_pos.le,a.scale_pos]

theorem apart (i : Fin 9) (j : Fin 1) :
    Disjoint (a.inner.row.window i).inside (a.outer.row.window j).inside :=
  Set.disjoint_left.mpr (fun _ hi hj => (a.near i hi).asymm (a.middle j hj).1)

def row : Row U P 21 := by
  let close := a.inner.row.join a.outer.row a.apart
  have closer (i : Fin 10) : (close.window i).inside ⊆ {F | |F-a.T| < a.q} := by
    apply Row.join_region
    · intro j F hf
      exact (a.near j hf).trans (by linarith only [a.scale_pos])
    · exact fun j _ hf => (a.middle j hf).2
  exact close.join a.far (fun i j =>
    Set.disjoint_left.mpr (fun F hi hj => (closer i hi).not_ge (a.distance j F hj)))

end Central

/-- The 40 tangency probes are fixed by the polynomial checks.
The remaining 37 each need a return crossing. -/
theorem with_models {v : Plane → Plane} (hv : LocallyLipschitz v)
    {U : Fin 7 → Set ℝ} {P : Fin 7 → ℝ → ℝ}
    (bands : ∀ i, Band v (U i) (P i)) (hs : Separated bands)
    (a : Central (U 0) (P 0)) (b : Central (U 1) (P 1))
    (c : Row (U 2) (P 2) 8) (d : Row (U 3) (P 3) 1)
    (e : Row (U 4) (P 4) 3) (f : Row (U 5) (P 5) 3)
    {D C T k : ℝ} (h : Tangency.Range D C)
    (g : (Probes.ordinary h).Estimate (U 6) (P 6) T k) :
    (77 : ℕ∞) ≤ (hyperbolicCycles v).encard := by
  have H := count_brackets hv bands (Row.seven a.row b.row c d e f g.row) hs
  simpa only [size_sum,Nat.cast_ofNat] using H

end
end Quartic77.Count
