import Quartic75.Low.LOCover
import Quartic75.Deep.DPThirtySix

/-! # Forty-four distinct hyperbolic cycle images of the fixed rational quartic -/

namespace LowChord
open Quartic75 Dynamics

noncomputable def allWindows : Center75.WindowData 11 :=
  certifiedWindows LateChord.Cert.complete DeepChord.Cert.P10.evidence DeepChord.Cert.P11.evidence

theorem forty_four_images :
    ∃ v : Center75.Index 11 → Set Plane, Function.Injective v ∧
      ∀ i, Center75.Image allWindows i (v i) :=
  Center75.images_of_windows allWindows

theorem forty_four : (44 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Center75.count_of_windows allWindows

#print axioms forty_four_images
#print axioms forty_four
end LowChord

