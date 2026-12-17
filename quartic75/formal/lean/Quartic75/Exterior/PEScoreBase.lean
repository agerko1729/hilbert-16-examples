import Quartic75.Exterior.PEPanelData
import Quartic75.Exterior.PERegular

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Verify

def Ratio (F R : ℝ) : Prop :=
  (Z F ≤ Yp ∧ ∃ jf v, Sum (ratioC F) jf v ∧ 1/10^10 ≤ jf ∧ R = jf⁻¹) ∨
  (Yp ≤ Z F/4 ∧ R = 0)

def score (F R j u b p t c : ℝ) :=
  (B (epX true)+j)*R/(-K (l F)) + u - b/(-K (l F)) + p +
    (c + B (l F)/K (l F) - LowChord.Fractions.sl - (Data.g:ℝ)/Ym) + t

end Verify

end
end PeakEarly
