import Quartic75.Exterior.PKArcTerms
import Quartic75.Exterior.PKFixed

/-! # Two height derivatives of the full and cut peak integrals -/
namespace PKChord
open Quartic75 Function Filter Set MeasureTheory
open scoped Topology
open Cap75 (d1 d2)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "I" => Ioo (0:ℝ) 1

namespace Arc
open LateChord.ArcSize

private lemma sym_smooth (ht : Good l) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry (density true)) (l,s) :=
  contDiffAt_const.mul (terms ht hs).1

private lemma part_smooth (ht : Good l) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry part) (l,s) :=
  (terms ht hs).2.sub (terms ht hs).1

theorem whole_first (ht : Good l) : HasDerivAt whole (fixed (d1 (density true)) l) l := by
  refine fixed_der (C:=10^18) ht (fun _ h _ hs => (sym_smooth h hs).of_le (by norm_num))
    (fun _ hs => (sym_jet ht hs).val.trans (by norm_num)) ?_
  exact fun _ h _ hs => (sym_jet h hs).step.first

theorem whole_second (ht : Good l) :
    HasDerivAt (deriv whole) (fixed (d1 (d1 (density true))) l) l := by
  have he : deriv whole =ᶠ[𝓝 l] fixed (d1 (density true)) :=
    ht.eventually.mono (fun _ hx => (whole_first hx).deriv)
  refine (fixed_der (C:=10^31) ht (fun _ h _ hs => Cap75.d1_smooth (sym_smooth h hs))
    (fun _ hs => (sym_jet ht hs).step.first.trans (by norm_num))
    (fun _ h _ hs => (sym_jet h hs).second)).congr_of_eventuallyEq he

theorem whole_bound (ht : Good l) : |deriv (deriv whole) l| ≤ 10^31 := by
  rw [(whole_second ht).deriv]
  exact fixed_bound (fun _ hs => (sym_jet ht hs).second)

private lemma tip (ht : Good l) (i : Bool) : ContDiffAt ℝ 1 (y i) l :=
  LateChord.Leibniz.smooth_of_twice (ht.eventually.mono (fun _ hx => ⟨hx.y_der i,hx.y_der2 i⟩))

private lemma patch_mem (ht : Good l) (hs : s ∈ Icc (y true l) (y false l)) : s ∈ I :=
  ⟨by linarith only [hs.1,ht.lower],by linarith only [hs.2,ht.upper]⟩

private lemma regular (ht : Good l) : LateChord.Leibniz.Regular (y true) (y false) part l :=
  ⟨tip ht true,tip ht false,ht.order.le,fun _ hs => (part_smooth ht (patch_mem ht hs)).of_le (by norm_num)⟩

private lemma regular' (ht : Good l) : LateChord.Leibniz.Regular (y true) (y false) (d1 part) l :=
  ⟨tip ht true,tip ht false,ht.order.le,fun _ hs => Cap75.d1_smooth (part_smooth ht (patch_mem ht hs))⟩

theorem patch_der (ht : Good l) : DifferentiableAt ℝ patch l :=
  (LateChord.Leibniz.hasDerivAt (ht.eventually.mono fun _ hx => regular hx)).differentiableAt

theorem patch_second (ht : Good l) :
    HasDerivAt (deriv patch) (LateChord.Leibniz.boundary (y false) part l -
      LateChord.Leibniz.boundary (y true) part l +
      LateChord.Leibniz.integral (y true) (y false) (d1 (d1 part)) l) l :=
  LateChord.Leibniz.second (ht.eventually.mono fun _ hx => regular hx)
    (ht.eventually.mono fun _ hx => regular' hx) (ht.y_der2 true) (ht.y_der2 false)

private lemma boundary (ht : Good l) (i : Bool) : |LateChord.Leibniz.boundary (y i) part l| ≤ 10^32 := by
  have hs : y i l ∈ I :=
    ⟨lt_trans (by norm_num) (ht.y_size i).1,lt_trans (ht.y_size i).2 (by norm_num)⟩
  have h := part_jet ht hs
  have hv := ht.y_bound i
  have h1 := prod (ht.y2_bound i) h.val
  have h2 := prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) hv) h.step.first
  have h3 := prod (prod hv hv) (part_tip ht i)
  unfold LateChord.Leibniz.boundary
  rw [pow_two]
  exact (plus (plus h1 h2) h3).trans (by norm_num)

private lemma interior (ht : Good l) :
    |LateChord.Leibniz.integral (y true) (y false) (d1 (d1 part)) l| ≤ 10^31 := by
  have hl : |y false l - y true l| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.order.le)]
    linarith only [ht.lower,ht.upper]
  have hs : uIoc (y true l) (y false l) ⊆ Icc (y true l) (y false l) := by
    rw [uIoc_of_le ht.order.le]
    exact Ioc_subset_Icc_self
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := d1 (d1 part) l)
    (fun _ hz => (part_jet ht (patch_mem ht (hs hz))).second)).trans
      (mul_le_of_le_one_right (by positivity) hl)

theorem patch_bound (ht : Good l) : |deriv (deriv patch) l| ≤ 10^33 := by
  rw [(patch_second ht).deriv]
  exact (plus (minus (boundary ht false) (boundary ht true)) (interior ht)).trans (by norm_num)

end Arc
namespace Good

theorem arc_der (ht : Good l) (full : Bool) : DifferentiableAt ℝ (arc full) l := by
  cases full
  · exact (Arc.whole_first ht).differentiableAt.add (Arc.patch_der ht)
  · exact (Arc.whole_first ht).differentiableAt.neg

private lemma arc_second (ht : Good l) (full : Bool) :
    HasDerivAt (deriv (arc full)) (if full then -deriv (deriv whole) l else
      deriv (deriv whole) l + deriv (deriv patch) l) l := by
  have h := (Arc.whole_second ht).differentiableAt.hasDerivAt
  cases full
  · have he : deriv (arc false) =ᶠ[𝓝 l] deriv whole + deriv patch :=
      ht.eventually.mono fun _ hx => deriv_add (Arc.whole_first hx).differentiableAt (Arc.patch_der hx)
    exact (h.add (Arc.patch_second ht).differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  · have he : deriv (arc true) = -(deriv whole) := deriv.neg'
    rw [he]
    exact h.neg

theorem arc_der2 (ht : Good l) (full : Bool) : DifferentiableAt ℝ (deriv (arc full)) l :=
  (ht.arc_second full).differentiableAt

theorem arc_bound (ht : Good l) (full : Bool) : |deriv (deriv (arc full)) l| ≤ 10^34 := by
  rw [(ht.arc_second full).deriv]
  cases full
  · exact (LateChord.ArcSize.plus (Arc.whole_bound ht) (Arc.patch_bound ht)).trans (by norm_num)
  · rw [if_pos rfl,abs_neg]
    exact (Arc.whole_bound ht).trans (by norm_num)

end Good
end
end PKChord
