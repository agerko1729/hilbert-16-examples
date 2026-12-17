import Quartic75.Exterior.PEVariation
import Quartic75.Exterior.PEJoin
import Quartic75.Exterior.PKCount
import Quartic75.Exterior.PKAnalysis
import Quartic75.Exterior.ARCertified
import Quartic75.Exterior.EAImages

/-! # Earlier and later peak windows are disjoint -/
namespace PeakEarly
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
namespace Cert

structure AllEvidence : Prop where
  p00 : 1/10^42 < (-1)*test P00.F0
  p01 : 1/10^42 < 1*test P01.F0
  p10 : 1/10^42 < 1*test P10.F0
  p11 : 1/10^42 < (-1)*test P11.F0

namespace AllEvidence
variable (W : AllEvidence)

def lowProbe : Bracket where
  lo := P00.F0
  hi := P01.F0
  sign := 1
  abs_sign := by norm_num
  order := Pair0.order
  low := P00.probe.range.1
  high := P01.probe.range.2
  width := Pair0.width
  neg := by linarith only [W.p00]
  pos := W.p01

def highProbe : Bracket where
  lo := P10.F0
  hi := P11.F0
  sign := -1
  abs_sign := by norm_num
  order := Pair1.order
  low := P10.probe.range.1
  high := P11.probe.range.2
  width := Pair1.width
  neg := by linarith only [W.p10]
  pos := W.p11

def early : Peak75.WindowData false 2 := windows oscillation ![W.highProbe,W.lowProbe] (by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | exact Cert.separated)

theorem early_large (i : Fin 2) : 15/100 < W.early.lo i := by
  fin_cases i
  · exact P11.mem.2
  · exact P01.mem.2

def lower (V : PKChord.Cert.AllEvidence) : Peak75.WindowData false 8 :=
  (V.lower PKChord.analysis).append W.early (fun i j =>
    (V.lower_small PKChord.analysis i).trans (W.early_large j))

end AllEvidence
end Cert

theorem fifty_nine_images_of_evidence (V : Center75.WindowData 11)
    (P : PKChord.Cert.AllEvidence) (W : Cert.AllEvidence) :
    ∃ v : Annular75.Index 8 1 → Set Plane, Function.Injective v ∧
      ∀ i, Annular75.Image V (W.lower P) (P.upper PKChord.analysis) RingChord.allWindows i (v i) :=
  Annular75.images_of_windows V (W.lower P) (P.upper PKChord.analysis) RingChord.allWindows

theorem fifty_nine_of_evidence (V : Center75.WindowData 11)
    (P : PKChord.Cert.AllEvidence) (W : Cert.AllEvidence) :
    (59 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Annular75.count_of_windows V (W.lower P) (P.upper PKChord.analysis) RingChord.allWindows

#print axioms fifty_nine_images_of_evidence
#print axioms fifty_nine_of_evidence
end
end PeakEarly

