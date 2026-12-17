import Quartic75.Medium.MCTransfer
import Quartic75.Medium.MCWall
import Quartic75.Medium.MCIntegral

/-! # The four right-contact windows in the scaled deficit coordinate -/

namespace MidChord
noncomputable section

theorem transfer_estimates : TransferEstimates :=
  ⟨fun hb => h_bounds hb, fun hb => h_slope hb, fun hb => ider hb, fun hb hc => ilip hb hc⟩

def Brackets.toWindows (q : Brackets) : Mid75.WindowData :=
  q.relabel transfer_estimates

#print axioms Brackets.toWindows
end
end MidChord

