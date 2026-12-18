import Quartic77.Upper.Detect.RayTerm
import Quartic77.Upper.Detect.Project

/-! Orientation and displacement of the two possible wall corrections. -/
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

local notation "Q₀" => Peak77.Nominal.Q
def endpoint (F : ℝ) (j : Bool) (x : ℝ) :=
  Lower77.pot x+sign j*(prim (uD F) (Q₀ x)-WP F (Q₀ x))

theorem ContactsAt.endpoint_eq {j : Bool} {F x y : ℝ} (c : ContactsAt j F x y) :
    endpoint F j x-endpoint F j y=minor F x y := by
  have hx : 0 < Q₀ x := c.left.1
  have hy : 0 < Q₀ y := c.right.1
  cases j
  · rw [c.neg.minor_eq,Peak77.Nominal.flux_int F hx hy,
        prim_diff (uD_cont F) hx hy,prim_diff (wD_cont F) hx hy]
    simp only [endpoint,WP,sign,Bool.false_eq_true,if_false]; ring
  rw [c.pos.minor_eq,Peak77.Nominal.flux_int F hy hx,
      prim_diff (uD_cont F) hy hx,prim_diff (wD_cont F) hy hx]
  simp only [endpoint,WP,sign,if_true];ring

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

variable {j : Bool} {a b t r : ℝ}
include p in
theorem wall_close (hg : |L (l.y t)| ≤ clip) (hx : 0 < sign j*l.x t) (hr : |l.x t-r| ≤ reach) :
    |corr l F j t-endpoint F j r| ≤ dec 1000000 := by
  have h := p.route.point t
  obtain ⟨hp,hq⟩ := h.to_contact hg hr
  have hw : orient (𝒲 l t)=sign j := orient_value
    ((by norm_num : (0:ℝ)<1/1000).trans_le (h.full hg hx).2)
  have he : |𝒬 l t-Q₀ r| ≤ dec 3000000 := hp.qk.1.sub.trans (small (by decide))
  obtain ⟨hu,hv⟩ := prim_near h.lowerF h.upperF ⟨h.area.lowerQ,Qmax _ _⟩ ⟨hq.lowerQ,Qmax _ _⟩ he
  change |prim (uD F) (𝒬 l t)-prim (uD F) (Q₀ r)| ≤ _ at hu
  change |WP F (𝒬 l t)-WP F (Q₀ r)| ≤ _ at hv
  have hz := h.wall_near hg hr
  have hd : 10^1*dec 2000000 ≤ dec 1000000 := small (by decide)
  unfold corr arc lowerPrimitive up endpoint
  rw [hw]
  rw [abs_le] at hu hv hz ⊢
  cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hz.1,hz.2,hd,dec_pos 2000000]

include p in
theorem wall_locate (h : ContactsAt j F a b) (ht : wallTrigger l F i j t=0) :
    (l.x t ≤ top j → |corr l F j t-endpoint F j a| ≤ dec 1000000) ∧
    (top j ≤ l.x t → |corr l F j t-endpoint F j b| ≤ dec 1000000) := by
  obtain ⟨_,hg,hx⟩ := wall_nonneg p.route.toTrack p.face ht.ge
  have hf := (p.route.point t).approx hg hx h (tiny.trans (wall_zero p.route.toTrack p.face ht).1.ge)
  exact ⟨fun ha => p.wall_close hg hx ((hf.1 ha).trans (dec_le (by decide))),
    fun hb => p.wall_close hg hx ((hf.2 hb).trans (dec_le (by decide)))⟩

theorem slipping (h : ContactsAt j F a b) (hr : (p.wall j).run) :
    |p.slip j+sign i*minor F a b| ≤ dec 700000 := by
  obtain ⟨ha,hb,hu,hv⟩ := (p.wall j).ends hr
  have hc := pos_of_mul_pos_left (wall_match_side p.route.toTrack p.face ha) hu.le
  have hd := neg_of_mul_pos_left (wall_match_side p.route.toTrack p.face hb) hv.le
  have hs := p.wall_locate h ha
  have ht := p.wall_locate h hb
  rw [←h.endpoint_eq,slip,abs_le]
  have he := two_dec (by decide : 700000+1 ≤ 1000000)
  cases i
  · simp only [sign,Bool.false_eq_true,if_false] at hc hd ⊢
    have hj := abs_le.mp (hs.2 (by linarith only [hc]))
    have hk := abs_le.mp (ht.1 (by linarith only [hd]))
    constructor <;> linarith only [hj.1,hj.2,hk.1,hk.2,he]
  simp only [sign,if_true] at hc hd ⊢
  have hj := abs_le.mp (hs.1 (by linarith only [hc]))
  have hk := abs_le.mp (ht.2 (by linarith only [hd]))
  constructor <;> linarith only [hj.1,hj.2,hk.1,hk.2,he]
end Trace
end Detect

end
end Quartic77.Upper
