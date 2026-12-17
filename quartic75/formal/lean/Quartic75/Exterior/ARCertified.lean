import Quartic75.Exterior.ARLabel
import Quartic75.Exterior.ARSign

/-! # Certified windows on the upper and lower half-annuli -/
namespace RingChord
noncomputable section
set_option autoImplicit false

theorem checks : Checks := ⟨signs,slopes⟩

def allWindows (j : Bool) : Annular75.WindowData j 3 := checks.windows j

#print axioms allWindows
end
end RingChord

