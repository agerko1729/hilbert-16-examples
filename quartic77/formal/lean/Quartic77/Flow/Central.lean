import Quartic77.Flow.Join
import Quartic77.Flow.CCPhysical
import Quartic77.Flow.CCScalar
import Quartic77.Flow.CCNominal
import Quartic77.Flow.CCCompare
import Quartic77.Rows

/-!
# The two clipped central families

The same single contour test applies to both half-planes. The variable
h here is a positive energy deficit. Its range includes both short
scales and extends to 32. Regularity, trajectory construction and
finite-parameter error bounds hold on that entire open interval.
-/

namespace Center77
open Set Quartic75.Dynamics Quartic77.Fixed Quartic77.Return
noncomputable section

def ret (j : Bool) := Scalar.ret (H j)
def disp (j : Bool) := Scalar.disp (H j)

def band (j : Bool) : Band Quartic77.Concrete.system Scalar.launch (ret j) :=
  Physical.band (bounds j)

theorem continuous (j : Bool) : ContinuousOn (ret j) Scalar.launch :=
  fun _ hx => (Scalar.ret_smooth (bounds j) hx).continuousAt.continuousWithinAt

theorem strict (j : Bool) {h : ℝ} (hx : h ∈ Scalar.launch) :
    HasStrictDerivAt (ret j) (deriv (ret j) h) h :=
  (Scalar.ret_smooth (bounds j) hx).hasStrictDerivAt (by norm_num)

theorem positive (j : Bool) {h : ℝ} (hx : h ∈ Scalar.launch) :
    0 < deriv (ret j) h := Scalar.ret_pos (bounds j) hx

theorem disp_eq (j : Bool) (h : ℝ) : disp j h = (ret j h - h)/sigma := rfl

theorem disp_deriv_eq (j : Bool) {h : ℝ} (hx : h ∈ Scalar.launch) :
    deriv (disp j) h = (deriv (ret j) h - 1)/sigma :=
  (((strict j hx).hasDerivAt.sub (hasDerivAt_id' h)).div_const sigma).deriv

/-- Both nominal comparisons refer to the same contour. -/
theorem value (j : Bool) {h : ℝ} (hx : h ∈ Scalar.launch) :
    |disp j h - Nominal.test h| ≤ 1/G := by
  rw [← Nominal.period j hx]
  exact Scalar.value_error_le (bounds j) hx

theorem slope (j : Bool) {h : ℝ} (hx : h ∈ Scalar.launch) :
    |deriv (disp j) h - deriv Nominal.test h| ≤ 1/G := by
  rw [← Nominal.slope j (Scalar.launch_subset hx)]
  exact Scalar.slope_error_le (bounds j) hx

theorem separated : Separated (U := fun _ : Bool => Scalar.launch) band := by
  intro i j hij x hx y hy _ _ he
  have hd := Physical.trace_disjoint (bounds i) (bounds j) hx hy (.inl hij)
  have h₀ := ((band i).segment x hx).enter
  exact Set.disjoint_left.mp hd h₀ (he ▸ h₀)

variable {n : ℕ}

theorem SignedWindows.crossing (s : SignedWindows n) (j : Bool) (i : Fin n) :
    Crossing (s.window i) (ret j) := by
  have hu := s.inside i
  have hv : Values (s.window i) (ret j) Nominal.test sigma (1/G) :=
    ⟨sigma_pos.ne',s.signs i,s.left i,s.right i,fun _ hx => value j (hu hx)⟩
  have hd : Slopes (s.window i) (ret j) Nominal.test (deriv Nominal.test)
      (fun _ d => (d-1)/sigma) (1/G) (1/G) := by
    refine ⟨by simp, s.simple i, ?_⟩
    intro h hx _
    have hh := hu ⟨hx.1.le,hx.2.le⟩
    refine ⟨deriv (ret j) h, strict j hh, positive j hh, ?_⟩
    rw [← disp_deriv_eq j hh]
    exact slope j hh
  exact crossing_of_estimates ((continuous j).mono hu) hv hd

def SignedWindows.row (s : SignedWindows n) (j : Bool) :
    Quartic77.Count.Row Scalar.launch (ret j) n :=
  ⟨s.window,fun i _ hx => s.inside i ⟨hx.1.le,hx.2.le⟩,s.separate,s.crossing j⟩

/-- Use the energy and conic signs to separate from entire-oval
returns and exterior returns in the same polynomial field. -/
structure Region (j : Bool) (S : Set Plane) : Prop where
  side : ∀ w ∈ S, if j then 0 < w.2 else w.2 < 0
  ellipse : ∀ w ∈ S, 0 < Chart.ellipse w
  height : ∀ w ∈ S, Chart.energy w < Chart.T
  reaches : ∃ w ∈ S, |Chart.L w| < eps^2

theorem region (j : Bool) {x : ℝ} (hx : x ∈ Scalar.launch) :
    Region j ((band j).segment x hx).trace := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (Physical.band_side (bounds j) hx (Ico_subset_Icc_self ht)).1
  · rintro _ ⟨t,ht,rfl⟩
    exact (Physical.band_side (bounds j) hx (Ico_subset_Icc_self ht)).2
  · rintro _ ⟨t,ht,rfl⟩
    exact (Physical.band_height (bounds j) hx (Ico_subset_Icc_self ht)).2.trans
      (sub_lt_self _ (by positivity))
  · obtain ⟨t,ht,hv⟩ := Physical.band_near_cut (bounds j) hx
    exact ⟨_,⟨t,⟨ht.1.le,ht.2⟩,rfl⟩,hv⟩

theorem row_images (r : ∀ j, Quartic77.Count.Row Scalar.launch (ret j) n) :
    ∃ f : Bool × Fin n → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Region i.1 (f i) := by
  choose x hx hf hd using fun j i => ((r j).crossing i).fixed
  have hu (j i) := (r j).inside i (hx j i)
  let f (z : Bool × Fin n) := ((band z.1).segment (x z.1 z.2) (hu z.1 z.2)).trace
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ he
    have hij : i = j := by
      by_contra hn
      exact separated i j hn _ (hu i p) _ (hu j q) (hf i p) (hf j q) he
    subst j
    change ((band i).segment (x i p) (hu i p)).trace =
      ((band i).segment (x i q) (hu i q)).trace at he
    have ex := (band i).mark_unique (hu i p) (hu i q) (hf i p)
      (he.symm ▸ (band i).mark_mem (hu i q) (hf i q))
    have e : p = q := by
      by_contra hn
      exact Set.disjoint_left.mp ((r i).separate p q hn) (hx i p) (ex.symm ▸ hx i q)
    subst q
    rfl
  · rintro ⟨i,p⟩
    obtain ⟨d,hd',hp,hn⟩ := hd i p
    exact ⟨(band i).cycle field_lipschitz (hu i p) (hf i p) hd' hp hn,region i (hu i p)⟩

theorem clipped_images (s : SignedWindows n) :
    ∃ f : Bool × Fin n → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Region i.1 (f i) :=
  row_images s.row

theorem clipped_count (s : SignedWindows n) :
    ((2*n:ℕ):ℕ∞) ≤ (hyperbolicCycles Quartic77.Concrete.system).encard := by
  have h := Quartic77.Count.count_brackets field_lipschitz
    (U := fun _ : Bool => Scalar.launch) band (Quartic77.Count.Row.rows s.row) separated
  simpa [two_mul] using h

end
end Center77
