import Quartic77.Upper.Detect.Middle
import Quartic77.Upper.Exterior.RayCapture
import Quartic77.Upper.Exterior.NegativeWhole
import Quartic77.Upper.Exterior.PeakTests

/-! The signed high-energy combinations restrict to the peak launch windows. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Clear (dec dec_pos dec_le small)
open Full77.Touch (two_dec)
open Peak77.Nominal (Turns uD wD uD_cont wD_cont prim prim_diff upper minor)
local notation "d" => (Data.d:ℝ)

open Lower77.Rise (dev)
open Lower77.Box.Lower (atlas)
variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)


theorem without_ray {j : Bool} (hA : atlas.Sound) (hi : 4818/100000 < Real.exp F)
    (hw : ∀ t,0 < sign j*𝒲 l t) (hn : ¬p.ray.run) (hr : (p.wall j).run)
    (hd : dec 10000 ≤ (pair F j).2-(pair F j).1) : False := by
  obtain ⟨a,b,h⟩ := p.route.toTrack.turns
  have hs := p.one_sheet h hw
  rw [mainTerm,if_neg hn,term,if_pos hr,zero_add] at hs
  have hu := (Lower77.Wall.height_floor hi.le).le
  have hv := pair_valid (p.used hr).1
  cases j
  · exact (Lower77.Tests.minus_minor hA hv.neg hu hd).not_ge (abs_le.mp hs).2
  exact (Lower77.Tests.plus_minor hv.pos hu hd).not_ge (abs_le.mp hs).1

theorem with_ray (hA : atlas.Sound) (hi : 4818/100000 < Real.exp F)
    (hw : ∀ t,0 < sign i*𝒲 l t) (hr : p.ray.run) : Γ ∈ Peak77.traces i := by
  obtain ⟨t,ht⟩ := p.outer hr
  apply Ray.capture p.route.toTrack ht.1 ht.2
  obtain ⟨a,b,h⟩ := p.route.toTrack.turns
  have hs := p.one_sheet h hw
  rw [mainTerm,if_pos hr,term] at hs
  have he := (p.route.point 0).upperF
  have hu := (Lower77.Wall.height_floor hi.le).le
  have hv := p.route.toTrack.deficit
  by_cases hg : (p.wall i).run
  · rw [if_pos hg] at hs
    have hc := pair_valid (p.used hg).1
    cases i
    · obtain ⟨n,hn⟩ := Lower77.Tests.minus_major hA h hc.neg hu he hv hs
      exact Peak77.Ray.lower hn
    exact False.elim ((Lower77.Tests.plus_major h hc.pos hu).not_ge (abs_le.mp hs).1)
  rw [if_neg hg,add_zero] at hs
  have hc := Peak77.Whole.trap_test he hv h hs
  cases i
  · have hn (s : ℝ) : 𝒲 l s < 0 := by simpa [sign] using hw s
    exact False.elim (p.no_negative_whole hc hg hn hr)
  exact Peak77.Ray.upper hc
end Trace
end Detect

end
end Quartic77.Upper
