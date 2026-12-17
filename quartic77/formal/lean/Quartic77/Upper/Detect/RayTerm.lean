import Quartic77.Upper.Detect.Gauge
import Quartic77.Upper.Detect.TurnNear
import Quartic77.Upper.Exterior.Minor

/-! The oriented radial contribution differs very little from the scalar whole contour integral. -/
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

theorem prim_near {F x y : ℝ} (hl : -30 < F) (hr : F ≤ 0)
    (hx : x∈Icc (dec 20) 1) (hy : y∈Icc (dec 20) 1) (hh : |x-y| ≤ dec 3000000) :
    |prim (uD F) x-prim (uD F) y| ≤ dec 2000000 ∧ |WP F x-WP F y| ≤ dec 2000000 := by
  have close {g : ℝ → ℝ} (hc : ∀ {z},0 < z → ContinuousAt g z)
      (hb : ∀ z∈Icc (dec 20) 1,|g z| ≤ 10^110000) :
      |prim g x-prim g y| ≤ dec 2000000 := by
    have hd (z : ℝ) (hz : z∈Icc (dec 20) 1) :
        HasDerivWithinAt (prim g) (g z) (Icc (dec 20) 1) z :=
      (prim_der hc ((dec_pos _).trans_le hz.1)).hasDerivWithinAt
    have ht : |prim g x-prim g y| ≤ 10^110000*|x-y| :=
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy hx
    exact (ht.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans (small (by decide))
  have hu (z : ℝ) (hz : z∈Icc (dec 20) 1) := kernels hl hr hz.1 hz.2
  refine ⟨close (uD_cont F) fun z hz => (hu z hz).1,?_⟩
  rw [WP,WP,sub_sub_sub_cancel_right]
  exact close (wD_cont F) fun z hz => (hu z hz).2

theorem sign_neg {i k : Bool} (h : i ≠ k) : sign k= -sign i := by
  cases i <;> cases k <;> simp_all [sign]

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

variable {a b : ℝ}
include p in
theorem up_near {t r : ℝ} (h : |𝒬 l t-r| ≤ dec 20000000) (hr : r ≤ 1) :
    |up l F t-prim (uD F) r| ≤ dec 2000000 := by
  have hs := p.route.point t
  have hu : dec 13 < 𝒬 l t := hs.lowerQ
  have hi : dec 20 ≤ r := by
    linarith only [hu,(abs_le.mp h).2,dec_le (by decide : 20 ≤ 20000000),two_dec (by decide : 13+1 ≤ 20)]
  exact (prim_near hs.lowerF hs.upperF ⟨hs.area.lowerQ,Qmax _ _⟩ ⟨hi,hr⟩
    (h.trans (dec_le (by decide)))).1

theorem rising (h : Turns F a b) (hr : p.ray.run) :
    |p.rise+sign i*upper F a b| ≤ dec 1000000 := by
  have hi : b ≤ 1 := (Peak77.Whole.turns_pair h).2.2.1.le.trans Peak77.Whole.bounds.2.2.le
  have ha {t : ℝ} (hu : Outer l i t) :=
    p.up_near ((turn_distance p.route p.face h hu.1).1 hu.2) (h.order.le.trans hi)
  have hb {t : ℝ} (hu : Inner l i t) := p.up_near ((turn_distance p.route p.face h hu.1).2 hu.2) hi
  have hs (x y : ℝ) (hx : |x-prim (uD F) a| ≤ dec 2000000)
      (hy : |y-prim (uD F) b| ≤ dec 2000000) :
      |2*sign i*(y-x)+sign i*upper F a b| ≤ dec 1000000 := by
    rw [show 2*sign i*(y-x)+sign i*upper F a b=sign i*(2*(y-x)+upper F a b) by ring,
      abs_mul,sign_abs,one_mul,upper,prim_diff (uD_cont F) h.pos (h.pos.trans h.order),abs_le]
    have hh : 10^1*dec 2000000 ≤ dec 1000000 := small (by decide)
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2,hh,dec_pos 2000000]
  unfold rise
  rcases classify p.route.toTrack p.face p.ray hr with ⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
  · rw [show sign k=sign i from congrArg sign he.symm];exact hs _ _ (ha h₁) (hb h₂)
  rw [sign_neg he,show 2*(-sign i)*(up l F p.ray.b-up l F p.ray.a)=
    2*sign i*(up l F p.ray.a-up l F p.ray.b) by ring]
  exact hs _ _ (ha h₂) (hb h₁)
end Trace
end Detect

end
end Quartic77.Upper
