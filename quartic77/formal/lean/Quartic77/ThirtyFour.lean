import Quartic77.Assembly
import Quartic77.Exterior.AnnularSix

/-! No hypothesis is needed for the first 14 central pairs and 3 annular pairs. -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set Fixed
noncomputable section

theorem at_least_34 : (34:ℕ∞) ≤ (hyperbolicCycles system).encard := by
  have h := add_regions clipped_28 Exterior.six (show (0:ℕ∞) ≤ Full77.central.encard from bot_le)
  simpa using h

/-- Seven more pairs can be inserted between the ten small windows
and the four low ones. Bounds refer to the positive height deficit. -/
theorem clipped_42_of_seven (a : Center77.SignedWindows 7)
    (ha : ∀ i, 1/10000 ≤ (a.window i).left)
    (hb : ∀ i, (a.window i).right ≤ Chart.T - Low77.g4) :
    (42:ℕ∞) ≤ clipped.encard := by
  obtain ⟨s,hs⟩ := Low77.first_four
  have ht (i) : 1/10000 ≤ (s.window i).left := by
    linarith only [hs i,Low77.g4_right,Center77.Shape.T_floor]
  have hd := a.apart s hb hs
  let q := a.join s hd
  have hq (i) : 1/10000 ≤ (q.window i).left :=
    a.all_join (P:=fun w => 1/10000 ≤ w.left) s hd ha ht i
  obtain ⟨f,hf,hm⟩ := Center77.extendTen q hq
  exact clipped_lower hf hm

/-- The only remaining inputs to this lower bound are scalar estimates
for seven pairs, nine individual peak cycles and twenty whole ovals. -/
theorem lower_of_remaining (a : Center77.SignedWindows 7)
    (ha : ∀ i, 1/10000 ≤ (a.window i).left)
    (hb : ∀ i, (a.window i).right ≤ Chart.T - Low77.g4)
    (b : Peak77.WindowData false 8) (c : Peak77.WindowData true 1)
    (d : Full77.Rescale.Evidence) :
    (77:ℕ∞) ≤ (hyperbolicCycles system).encard := by
  exact add_regions (clipped_42_of_seven a ha hb) (Exterior.count ⟨b,c,Ring77.certified⟩)
    (Full77.twenty_of_evidence d)

end
end Quartic77.Concrete
