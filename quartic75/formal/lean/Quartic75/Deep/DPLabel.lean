import Quartic75.Deep.DPIntegral
import Quartic75.Deep.DPWall
import Quartic75.Deep.DPReduction
import Quartic75.Deep.DPLabelBase

/-! # Comparison using the second derivative relative to the turn value -/

namespace DeepChord
open Set Filter Quartic75
open scoped Topology
open Center75.Nominal (test)
noncomputable section
set_option autoImplicit false

variable {l : ℝ}

theorem Good.deriv_eq (hl : Good l) : deriv N l = deriv wall l + deriv arc l := by
  have he : N =ᶠ[𝓝 l] (fun t => wall t + arc t) :=
    hl.eventually.mono (fun _ ht => N_eq ht)
  exact ((hl.wall_der.hasDerivAt.add hl.arc_der.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem Good.n_der2 (hl : Good l) :
    HasDerivAt (deriv N) (deriv (deriv wall) l + deriv (deriv arc) l) l := by
  have he : deriv N =ᶠ[𝓝 l] (fun t => deriv wall t + deriv arc t) :=
    hl.eventually.mono (fun _ ht => ht.deriv_eq)
  exact (hl.wall_der2.hasDerivAt.add hl.arc_der2.hasDerivAt).congr_of_eventuallyEq he

theorem Good.n_bound (hl : Good l) : |deriv (deriv N) l| ≤ 10^29*tau l := by
  rw [hl.n_der2.deriv]
  refine ((abs_add_le _ _).trans (add_le_add hl.wall_bound hl.arc_bound)).trans ?_
  linarith only [tau_pos l]

theorem Good.n_small (hl : Good l) : |deriv (deriv N) l| ≤ 2/10^86 := by
  linarith only [hl.n_bound,hl.small.2]

namespace Bracket
variable (B : Bracket)

theorem slope_h {t : ℝ} (ht : t ∈ Icc (h B.hi) (h B.lo)) :
    1/Center75.G < |deriv test t| :=
  B.slope_h_of_bound (fun l hl => (B.good l hl).n_der2.differentiableAt)
    (fun l hl => (B.good l hl).n_small) ht

def toWindows : Center75.WindowData 1 where
  lo _ := h B.hi
  hi _ := h B.lo
  sign _ := -B.sign
  abs_sign _ := by rw [abs_neg,B.abs_sign]
  windows _ := ⟨B.good_hi.h_bounds.1,h_anti B.ordered,B.good_lo.h_bounds.2⟩
  separated := by intro i j hij; omega
  left _ := B.left
  right _ := B.right
  slope _ _ ht := B.slope_h ht

end Bracket

def windows (e : LateChord.Cert.AllEvidence) (B : Bracket) : Center75.WindowData 7 :=
  appendWindow e.windows B.toWindows (separated e B)

theorem count_of_bracket (e : LateChord.Cert.AllEvidence) (B : Bracket) :
    (36 : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard :=
  Center75.count_of_windows (windows e B)

#print axioms count_of_bracket
end
end DeepChord

