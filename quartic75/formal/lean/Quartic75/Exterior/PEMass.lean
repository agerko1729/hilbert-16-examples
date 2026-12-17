import Quartic75.Exterior.PEData

/-! # Exact subtraction of the ellipse contribution in the peak tests -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

def EU (F z : ℝ) := H₂ z/(z^2 * delta * (ue z + uAbs F z))
def EW (F z : ℝ) := H₁ z/(z^2 * delta * (we z + wAbs F z))
def lowZ (F s : ℝ) := a F+(Z F-a F)*s^2
def Dlo (F s : ℝ) := 4*(Z F-a F)*s*uD F (lowZ F s)
def jump (F : ℝ) := Sp / weight F
def base (F : ℝ) := (∫ z in L..Z F, eU z+eW z)/weight F
def low (F : ℝ) := ∫ s in (0:ℝ)..1, Dlo F s
def patch (F : ℝ) := (∫ z in Z F..Y F, EW F z-EU F z) - 2*(∫ z in Y F..Ym, EU F z)
def body (F : ℝ) := jump F + low F - base F + patch F
def wall (F : ℝ) := (∫ x in l F..r F, R x) + B (l F) / K (l F)
def shift (F : ℝ) := (S (r F)-S (epX false))/weight F
def crest (F : ℝ) := 2*((∫ z in Ym..b F, uD F z) - (∫ z in Ym..A, eU z)/weight F)
def top := -2 * (∫ u in (0:ℝ)..-wallU (epX false), H₂ (EllipseRef.zu u)/(q*(EllipseRef.zu u)^2))

end
end PeakEarly
