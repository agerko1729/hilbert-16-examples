import Quartic77.Upper.Exhaustion
import Quartic77.Upper.TouchExclusion
import Quartic77.Upper.Detect.Capture
import Quartic77.Upper.Chord.Classification
import Quartic77.Upper.Full.Separation

/-! The three regions exhaust the polynomial plane for nonconstant periodic solutions. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Fixed
open Clear (energy dec dec_pos)

theorem cover (exterior : Lower77.Box.Lower.atlas.Sound)
    (whole : ∀ {Γ : Set Plane} {l : ChartLoop Γ} {u : ℝ},
      Whole77.High l u → Γ ∈ Full77.Upper.found) :
    Concrete.periodicImages ⊆
      (Center77.Upper.divided ∪ Full77.Upper.found) ∪ Exterior.regular := by
  intro Γ hp
  obtain ⟨l⟩ := chart_loop hp
  rcases l.regions hp with hk | hk
  · left
    have hd : 3*dec 4000 < |energy (l.x 0) (l.y 0)-Chart.T| := Full77.Touch.avoid l hp hk 0
    rcases le_total (energy (l.x 0) (l.y 0)) Chart.T with hc | hc
    · rw [abs_of_nonpos (sub_nonpos.mpr hc)] at hd
      have hh : energy (l.x 0) (l.y 0) < Chart.T-2*dec 4000 := by
        linarith only [hd,dec_pos 4000]
      exact .inl ⟨hp,l,0,hk 0,hh⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hd
    have hh : Chart.T+2*dec 4000 ≤ energy (l.x 0) (l.y 0) := by
      linarith only [hd,dec_pos 4000]
    exact .inr (whole (Whole77.high_of_energy hp (hk 0) hh))
  exact .inr (Detect.exterior exterior l hp hk)

end Quartic77.Upper
