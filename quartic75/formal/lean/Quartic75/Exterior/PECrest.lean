import Quartic75.Exterior.PECrestEq
import Quartic75.Exterior.PECrestRate
import Quartic75.Exterior.PEContactDeriv

/-! # Replacing the upper turn correction by its ellipse integral -/
namespace PeakEarly
noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
variable {F : ℝ}

theorem Good.crest_error (ht : Good F) : |PeakEarly.crest F-top| ≤ 1/10^50 := by
  rw [Crest.eq_reduced ht,Crest.top_eq]
  exact (Crest.err (Crest.b_band ht) ht.crest.2).trans (by linarith only [ht.crest.1])

theorem Good.crest_has (ht : Good F) :
    HasDerivAt PeakEarly.crest (deriv Crest.reduced (b F)*deriv b F) F := by
  have hg := (Crest.rate (Crest.b_band ht) ht.crest.2).1.hasDerivAt
  have hd := hg.comp F ht.b_der.differentiableAt.hasDerivAt
  exact hd.congr_of_eventuallyEq (ht.eventually.mono (fun _ ht => Crest.eq_reduced ht))

theorem Good.crest_der (ht : Good F) : DifferentiableAt ℝ PeakEarly.crest F :=
  ht.crest_has.differentiableAt

theorem Good.crest_slope (ht : Good F) : |deriv PeakEarly.crest F| ≤ 1/10^8 := by
  rw [ht.crest_has.deriv]
  exact (LateChord.ArcSize.prod (Crest.rate (Crest.b_band ht) ht.crest.2).2 ht.b_bound).trans
    (by norm_num)

#print axioms Good.crest_error
#print axioms Good.crest_slope
end
end PeakEarly
