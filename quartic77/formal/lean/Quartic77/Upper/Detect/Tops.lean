import Quartic77.Upper.Detect.Crests
import Quartic77.Upper.Exterior.WallConcave
import Quartic77.Upper.Exterior.Vertices
import Quartic77.Exterior.PKContact

/-! The stationary wall points and their two contacts at a lower level. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Lower77.Wall (ok between tangent slope interpolant)
open Lower77.Marks (lo hi properties)
open Quartic77.Fixed.Dyadic.Contact (height)
open Peak77.Nominal (Contacts Positive)
open PK77 (den)
variable {x y F l r : ℝ} {j : Bool}
theorem same (hx : 0 < sign j*x) (hy : 0 < sign j*y) : 0 < x*y := by
  cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul,neg_pos] at hx hy
  · exact mul_pos_of_neg_of_neg hx hy
  · exact mul_pos hx hy

theorem propSigns (j : Bool) : 0 < sign j*lo j ∧ 0 < sign j*hi j := by
  cases j <;> norm_num [sign,lo,hi,Lower77.Marks.lower]

structure Top (j : Bool) (x : ℝ) : Prop where
  fit : x ∈ Icc (lo j) (hi j)
  side : 0 < sign j*x
  point : ok x
  zero : den x=0

theorem peak_wall (j : Bool) : ∃ x,Top j x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := properties j
  have order : lo j ≤ hi j := by unfold hi;linarith
  have hc : Continuous den := continuous_iff_continuousAt.mpr (fun x => (PK77.Move.den_diff x).continuousAt)
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc order hc.continuousOn ⟨h₅.le,h₆.le⟩
  obtain ⟨ha,hb⟩ := propSigns j
  have hu := between ⟨h₁,h₃⟩ ⟨h₂,h₄⟩ (same ha hb) hx
  refine ⟨x,hx,?_,hu,hz⟩
  cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul,neg_pos] at ha hb ⊢
  · exact hx.2.trans_lt hb
  · exact ha.trans_le hx.1
def top (j : Bool) := Classical.choose (peak_wall j)
theorem summit (j : Bool) : Top j (top j) := Classical.choose_spec (peak_wall j)
def maxF (j : Bool) := height (top j)
theorem loss (hx : ok x) (hs : 0 < sign j*x) :
    height x+(x-top j)^2 ≤ maxF j := by
  have ht := summit j
  have ha := tangent ht.point hx (same ht.side hs)
  rw [Lower77.Wall.slope,ht.zero,zero_div] at ha
  unfold maxF;linarith only [ha]

structure ContactsAt (j : Bool) (F l r : ℝ) : Prop where
  ord : l < top j ∧ top j < r
  ls : 0 < sign j*l
  rs : 0 < sign j*r
  left : ok l
  right : ok r
  fh : height l=F
  gh : height r=F

theorem exists_contacts (hf : F < maxF j) : ∃ l r, ContactsAt j F l r := by
  have he := summit j
  cases j
  · have hs : top false < 0 := by simpa [sign] using he.side
    obtain ⟨l,r,h,hl,hr⟩ := Peak77.Nominal.exists_negative he.point.1 he.point.2 hs hf
    exact ⟨l,r,⟨hl,hr⟩,by simpa [sign] using hl.trans hs,by simpa [sign] using h.neg,
      h.left,h.right,h.lo,h.hi⟩
  · have hs : 0 < top true := by simpa [sign] using he.side
    obtain ⟨l,r,h,hl,hr⟩ := Peak77.Nominal.exists_positive he.point.1 he.point.2 hs hf
    exact ⟨l,r,⟨hl,hr⟩,by simpa [sign] using h.pos,by simpa [sign] using hs.trans hr,
      h.left,h.right,h.lo,h.hi⟩

namespace ContactsAt
theorem neg (h : ContactsAt false F l r) : Contacts F l r :=
  ⟨h.ord.1.trans h.ord.2,by simpa [sign] using h.rs,h.left,h.right,h.fh,h.gh⟩
theorem pos (h : ContactsAt true F l r) : Positive F l r :=
  ⟨h.ord.1.trans h.ord.2,by simpa [sign] using h.ls,h.left,h.right,h.fh,h.gh⟩
end ContactsAt

theorem slope_side (hx : ok x) (hs : 0 < sign j*x) :
    2*(top j-x)^2 ≤ (top j-x)*slope x := by
  have ha := tangent hx (summit j).point (same hs (summit j).side)
  have hb := loss hx hs
  unfold maxF at hb
  linarith only [ha,hb]

theorem slope_left (hx : ok x) (hs : 0 < sign j*x) (ht : x ≤ top j) : 0 ≤ slope x := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [Lower77.Wall.slope,(summit j).zero,zero_div]
  exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*(top j-x)^2).trans (slope_side hx hs))
    (sub_pos.mpr ht)
theorem slope_right (hx : ok x) (hs : 0 < sign j*x) (ht : top j ≤ x) : slope x ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [Lower77.Wall.slope,(summit j).zero,zero_div]
  exact nonpos_of_mul_nonneg_right ((by positivity : 0 ≤ 2*(top j-x)^2).trans (slope_side hx hs))
    (sub_neg.mpr ht)

theorem diff_height (hx : ok x) (hy : ok y) (hs : 0 < sign j*x) (ht : 0 < sign j*y)
    (he : (x ≤ top j ∧ y ≤ top j) ∨ (top j ≤ x ∧ top j ≤ y)) :
    (x-y)^2 ≤ |height x-height y| := by
  have a := tangent hx hy (same hs ht)
  have b := tangent hy hx (same ht hs)
  rcases he with h|h <;> rcases le_total x y with u|u
  · linarith only [b,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (slope_left hy ht h.2),
      neg_le_abs (height x-height y)]
  · linarith only [a,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (slope_left hx hs h.1),
      le_abs_self (height x-height y)]
  · linarith only [a,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) (slope_right hx hs h.1),
      le_abs_self (height x-height y)]
  · linarith only [b,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u) (slope_right hy ht h.2),
      neg_le_abs (height x-height y)]
end Detect

end
end Quartic77.Upper
