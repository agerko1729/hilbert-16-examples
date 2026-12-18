import Quartic77.Upper.Low.Motion

/-! # A short wall interval confines every approach to its summit -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
open Quartic77.Fixed.Dyadic.Contact (height)
open Lower77.Wall (tangent slope)
noncomputable section
set_option autoImplicit false
namespace Narrow
variable {Γ : Set Plane} {l : ChartLoop Γ} {F a b x y z w t : ℝ} {j : Bool}

theorem short (h : Spot F x y) (hg : |L y| ≤ clip) (hj : 0 < sign j*x)
    (hp : ContactsAt j F a b) (hb : b-a ≤ 1/10^100) : |x-top j| ≤ 1/10^98 := by
  have hf : F-1/10^200 ≤ height x := by
    linarith only [h.weak hg,decade (by decide : 200 ≤ 38000000)]
  have hl : a-1/10^100 ≤ x := by
    rcases le_total x a with he|he
    · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
        (slope_left hp.left hp.ls hp.ord.1.le)
      have ht := tangent hp.left (h.ok' hg) (same hp.ls hj)
      rw [hp.fh] at ht
      nlinarith only [hf,ht,hn]
    · linarith only [he]
  have hr : x ≤ b+1/10^100 := by
    rcases le_total b x with he|he
    · have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he)
        (slope_right hp.right hp.rs hp.ord.2.le)
      have ht := tangent hp.right (h.ok' hg) (same hp.rs hj)
      rw [hp.gh] at ht
      nlinarith only [hf,ht,hn]
    · linarith only [he]
  rw [abs_le];constructor <;>linarith only [hl,hr,hp.ord.1,hp.ord.2,hb]

theorem nearby (h : Spot F x y) (g : Spot F z w)
    (hx : |x-top j| ≤ 1/10^98) (hz : |z-top j| ≤ 1/10^98)
    (hy : |L y| ≤ clip) (hw : |L w| ≤ clip) : |Q x y-Q z w| ≤ 1/10^96 := by
  have he : |x-z| ≤ 2/10^98 := by
    rw [abs_le];constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hz).1,(abs_le.mp hz).2]
  have ht : |y-w| ≤ 2/10^98 := by
    change |y+(Data.d:ℝ)| ≤ clip at hy
    change |w+(Data.d:ℝ)| ≤ clip at hw
    have hv : clip ≤ 1/10^98 := decade (by decide)
    rw [abs_le];constructor <;> linarith only [hv,(abs_le.mp hy).1,(abs_le.mp hy).2,(abs_le.mp hw).1,(abs_le.mp hw).2]
  have ha := abs_le.mp (Cap77.Geom.prod he (Cap77.Geom.plus h.disk.left g.disk.left))
  have hb := abs_le.mp (Cap77.Geom.prod ht (Cap77.Geom.plus h.disk.right g.disk.right))
  rw [show Q x y=1-x^2-y^2 from Chart.Q_formula _ _,show Q z w=1-z^2-w^2 from Chart.Q_formula _ _,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

def pinned (l : ChartLoop Γ) (j : Bool) := ∀ t, |L (l.y t)| ≤ clip → |l.x t-top j| ≤ 1/10^98

theorem reference (h : Track l F) (hn : ∀ t, 𝒰 l t ≠ 0) (hh : 130/10000 < Real.exp F)
    (hp : pinned l j) : ∃ u, |L (l.y u)| = clip ∧ ∀ t, |𝒬 l t-𝒬 l u| ≤ 1/10^96 := by
  obtain ⟨a,b,ha,hb,hg⟩ := extreme h hn hh
  obtain ⟨v,hv⟩ := h.exits
  have hc : Continuous (fun s => |L (l.y s)|) := (l.toLoop.continuous.snd.add continuous_const).abs
  obtain ⟨u,hu⟩ := intermediate_value_univ a v hc ⟨ha,hv.le⟩
  have hs : |𝒬 l a-𝒬 l b| ≤ 1/10^96 := nearby (h.point a) (h.point b) (hp a ha) (hp b hb) ha hb
  refine ⟨u,hu,fun t => abs_le.mpr ?_⟩
  constructor <;> linarith only [(abs_le.mp hs).1,(hg t).1,(hg t).2,(hg u).1,(hg u).2]

end Narrow
end
end Quartic77.Upper.Detect
