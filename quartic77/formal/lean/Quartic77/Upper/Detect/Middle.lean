import Quartic77.Upper.Detect.Scalar
import Quartic77.Upper.Low.Saddle
import Quartic77.Upper.Low.Thresholds
import Quartic77.Upper.Low.Exclusion

/-! There is no exterior periodic orbit in the intervening saddle range. -/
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

theorem sign_index {i j : Bool} {x : ℝ} (hi : 0 < sign i*x) (hj : 0 < sign j*x) : i=j := by
  by_contra! he
  rw [sign_neg he,neg_mul] at hj
  exact hi.not_ge (neg_pos.mp hj).le

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

include p in
theorem sheet (hf : 130/10000 < Real.exp F) : ∃ j,∀ t,0 < sign j*𝒲 l t :=
  signs (continuous_iff_continuousAt.mpr fun t => (dw l t).continuousAt) fun t =>
    abs_pos.mp ((by positivity : (0:ℝ)<1/10^30).trans_le (p.route.toTrack.above_saddle hf t))

theorem sheet_index {j n : Bool} (hw : ∀ t,0 < sign j*𝒲 l t) (hr : (p.wall n).run) : j=n := by
  obtain ⟨t,ht⟩ := (p.used hr).2
  exact sign_index (hw t) ht

theorem face_index {j : Bool} (hw : ∀ t,0 < sign j*𝒲 l t) (hr : p.ray.run) : j=i := by
  obtain ⟨t,ht⟩ := p.outer hr
  exact sign_index (hw t) ((p.route.point t).whalf ht.1 (p.face t))

theorem both_walls (hl : (p.wall false).run) (hr : (p.wall true).run) : Real.exp F ≤ 130/10000 := by
  by_contra! he
  obtain ⟨j,h⟩ := p.sheet he
  exact (by decide : false ≠ true) ((p.sheet_index h hl).symm.trans (p.sheet_index h hr))

theorem not_empty (ha : ∀ j,active F j) (hr : ¬p.ray.run) (hu : ¬(p.wall false).run)
    (hv : ¬(p.wall true).run) : False := by
  apply p.route.toTrack.approach
  intro t
  refine ⟨?_,p.route.toTrack.avoiding (p.avoidance hr) t⟩
  by_contra! he
  obtain ⟨j,hs⟩ := (p.route.point t).side he.le
  have hn : ¬(p.wall j).run := by cases j <;> assumption
  exact he.not_ge (p.inert hn (ha j) hs).le

include p in
theorem middle (lo : -5541/1000 ≤ F) (hi : Real.exp F ≤ 4818/100000) : False := by
  obtain ⟨a,b,h⟩ := p.route.toTrack.turns
  have hu := (pair_valid (low_active hi false)).neg
  have hv := (pair_valid (low_active hi true)).pos
  have he : Lower77.Low.Margins (upper F a b) (corrSum F false) (corrSum F true) :=
    Lower77.Low.margins h hu hv lo hi
  have hr : 1/Center77.G ≤ 1 := by
    rw [Center77.G,←dec_inv]
    exact (dec_le (by decide : 0 ≤ 50000)).trans (by simp [dec])
  have hs := (p.scalar h).trans hr
  by_cases h₀ : p.ray.run <;> by_cases h₁ : (p.wall false).run <;> by_cases h₂ : (p.wall true).run <;>
    simp only [mainTerm,term,h₀,h₁,h₂,if_true,if_false,add_zero,zero_add] at hs
  · exact (Lower77.Low.all_three h hu hv lo (p.both_walls h₁ h₂)).not_ge hs
  · exact he.whole_left.not_ge hs
  · exact he.whole_right.not_ge hs
  · exact he.whole.not_ge hs
  · exact he.both.not_ge hs
  · exact he.left.not_ge hs
  · exact he.right.not_ge hs
  · exact p.not_empty (low_active hi) h₀ h₁ h₂

theorem one_sheet {a b : ℝ} {j : Bool} (ht : Turns F a b)
    (hw : ∀ t,0 < sign j*𝒲 l t) : |p.mainTerm a b+p.term j| ≤ 1/Center77.G := by
  have he (n : Bool) (hn : j≠n) : p.term n=0 := by
    have ha : ¬(p.wall n).run := fun h => hn (p.sheet_index hw h)
    rw [term,if_neg ha]
  have hh := p.scalar ht
  cases j
  · rwa [he true (by decide),add_zero] at hh
  rwa [he false (by decide),add_zero] at hh
end Trace
end Detect

end
end Quartic77.Upper
