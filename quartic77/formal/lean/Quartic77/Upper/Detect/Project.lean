import Quartic77.Upper.Detect.Gauge
import Quartic77.Upper.Exterior.Minor

/-! Control of the wall primitive from a nearby orbit point. -/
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

open Tau (P ny)
open Quartic77.Fixed.Dyadic.ChordForm (wallPsi)
variable {F x y r : ℝ}
def reach := dec 10000000

namespace Spot
variable (h : Spot F x y) (hg : |L y| ≤ clip)
include h hg
theorem to_contact (hx : |x-r| ≤ reach) : Pair reach x y r (-d) ∧ Area r (-d) := by
  have h₁ : |x| ≤ 1 := by
    have hq : 0 < Q x y := h.posQ
    rw [show Q x y=1-x^2-y^2 from Chart.Q_formula _ _] at hq
    rw [abs_le];constructor <;> nlinarith only [hq,sq_nonneg y]
  have h₂ : |r| ≤ 2 := by
    have hv : reach ≤ 1 := (dec_le (by decide : 0 ≤ 10000000)).trans (by simp [dec])
    rw [abs_le] at hx h₁ ⊢
    constructor <;> linarith only [hx.1,hx.2,h₁.1,h₁.2,hv]
  have ha : Pair reach x y r (-d) :=
    h.area.pair h₂ (h.wall hg).disk.right (Clear.eps_le (by decide)) hx
      (by rw [sub_neg_eq_add];exact hg.trans (dec_le (by decide)))
  have hm : (10:ℝ)^250*reach ≤ dec 37000 := small (by decide)
  have hu := (abs_le.mp (ha.qk.1.sub.trans hm)).2
  have hw := (abs_le.mp (ha.qk.2.sub.trans hm)).1
  have hq : dec 20 ≤ Q r (-d) := by
    have hb : dec 13 < Q x y := h.lowerQ
    linarith only [hb,hu,dec_le (by decide : 20 ≤ 37000),two_dec (by decide : 13+1 ≤ 20)]
  have hk : dec 36002 ≤ -K x y := h.lowerK.le.trans_eq (abs_of_neg h.negative)
  refine ⟨ha,?_,hq,by linarith only [hk,hw,two_dec (by decide : 36002+1 ≤ 37000)]⟩
  rw [show Q r (-d) = 1-r^2-(-d)^2 from Chart.Q_formula _ _] at hq
  unfold Disk
  linarith only [hq,dec_pos 20]

theorem wall_near (hx : |x-r| ≤ reach) :
    |potW x y-primB x y-Lower77.pot r| ≤ dec 2000000 := by
  obtain ⟨ha,hb⟩ := h.to_contact hg hx
  have hc : |primB x y-primB r (-d)| ≤ dec 3000000 :=
    (ha.base h.area hb).1.sub.trans (small (by decide))
  have hv : |L y*P ny false x (-d)| ≤ dec 3000000 := by
    rw [abs_mul,mul_comm]
    exact (mul_le_mul (h.wall hg).nyB hg (abs_nonneg _) (by positivity)).trans (small (by decide))
  have inside (s : ℝ) (hs : s∈uIcc x r) : Area s (-d) := by
    refine (h.to_contact hg ?_).2
    rw [abs_le] at hx ⊢
    rcases mem_uIcc.mp hs with hs|hs <;> constructor <;> linarith only [hx.1,hx.2,hs.1,hs.2]
  have hd (s : ℝ) (hs : s∈uIcc x r) :
      HasDerivWithinAt Ring77.wallPot (wallPsi s) (uIcc x r) s :=
    (Ring77.wallPot_der (inside s hs).qp (inside s hs).kn).hasDerivWithinAt
  have he (s : ℝ) (hs : s∈uIcc x r) : |wallPsi s| ≤ 10^160000 := by
    rw [←(inside s hs).wallXid];exact (inside s hs).nxB
  have hf : |Ring77.wallPot x-Ring77.wallPot r| ≤ 10^160000*|x-r| :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd he right_mem_uIcc left_mem_uIcc
  have hj : |Ring77.wallPot x-Ring77.wallPot r| ≤ dec 3000000 :=
    (hf.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans (small (by decide))
  have hu : 10^1*dec 3000000 ≤ dec 2000000 := small (by decide)
  change |Ring77.wallPot x + L y*P ny false x (-d)-primB x y-(Ring77.wallPot r-primB r (-d))| ≤ _
  rw [abs_le] at hc hv hj ⊢
  constructor <;> linarith only [hc.1,hc.2,hv.1,hv.2,hj.1,hj.2,hu,dec_pos 3000000]
end Spot
end Detect

end
end Quartic77.Upper
