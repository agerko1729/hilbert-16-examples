import Quartic77.Upper.Detect.Landmarks

/-! No periodic orbit can fit inside one of the six rectangles. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Tau (den nx ny P diff Term first numer curl)
namespace Place
variable (t : Place) {x y : ℝ}
theorem strict {e : Term} (h : t.Near x y) (hp : 0 < t.lo e) : 0 < e.val true x y :=
  pos_of_mul_pos_right ((show (0:ℝ) < t.lo e by exact_mod_cast hp).trans_le (t.bounds e h).1) Chord.Mreal.le

theorem sense : ∃ s : ℝ, ∀ x y, t.Near x y → 0 < s*(diff true ny true x y-diff false nx true x y) := by
  have h₁ : ∃ s : ℝ, ∀ x y, t.Near x y → 0 < s*curl.val true x y := by
    rcases t.valid.2.2 with hu|hu
    · exact ⟨1,fun _ _ hn => mul_pos zero_lt_one (t.strict hn hu)⟩
    have hp : (t.hi curl : ℝ) < 0 := by exact_mod_cast hu
    exact ⟨-1,fun _ _ hn => mul_pos_of_neg_of_neg (by norm_num)
      (neg_of_mul_neg_right ((t.bounds curl hn).2.trans_lt hp) Chord.Mreal.le)⟩
  obtain ⟨s,hs⟩ := h₁
  refine ⟨s,fun x y h => ?_⟩
  unfold diff
  rw [←sub_div,←mul_div_assoc]
  exact div_pos (hs _ _ h) (sq_pos_of_pos (t.strict h t.valid.1))

theorem criterion {a b c d : ℝ} (hx : a<b) (hy : c<d) (hn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, t.Near x y) :
    ∃ s,Null.Rule a b c d s (P nx true) (P ny true) (diff false nx true)
      (fun x y => -first.val true x y) := by
  obtain ⟨s,hs⟩ := t.sense
  have hz (p : Plane) (hp : p ∈ Null.Box a b c d) : den.val true p.1 p.2 ≠ 0 :=
    (t.strict (hn _ hp.1 _ hp.2) t.valid.1).ne'
  have hc (n : Term) : ContinuousOn (uncurry (P n true)) (Null.Box a b c d) :=
    (n.continuous true).continuousOn.div (den.continuous true).continuousOn hz
  have hD : ContinuousOn (uncurry (diff false nx true)) (Null.Box a b c d) :=
    ((numer false nx).continuous true).continuousOn.div ((den.continuous true).pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (hz p hp))
  refine ⟨s,hx,hy,hc _,hc _,hD,(first.continuous true).neg.continuousOn,?_,?_,?_⟩
  · intro x hx y hy
    exact (nx.dy true x y).div (den.dy true x y) (hz (x,y) ⟨hx,hy⟩)
  · intro x hx y hy
    have h := hn _ (Ioo_subset_Icc_self hx) _ hy
    exact ⟨_,(ny.dx true x y).div (den.dx true x y) (t.strict h t.valid.1).ne',hs _ _ h⟩
  · intro y hy
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (first.dx true x y).neg.continuousAt.continuousWithinAt)
    intro x hx
    exact (first.dx true x y).neg.deriv.trans_lt
      (neg_neg_of_pos (t.strict (hn _ (interior_subset hx) _ hy) t.valid.2.1))

theorem excludes {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
    (hx : ∀ u, |l.x u-t.x| < radius) (hy : ∀ u, |l.y u-t.y| ≤ radius) : False := by
  have hr : 0 < radius := Clear.dec_pos _
  obtain ⟨s,hs⟩ := t.criterion (a:=t.x-radius) (b:=t.x+radius) (c:=t.y-radius) (d:=t.y+radius)
    (by linarith) (by linarith) (by
      intro x hx y hy
      unfold Near
      rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])
  refine hs.avoid_scaled l.toLoop (e:= -1) (by norm_num) ?_ ?_ ?_ ?_
  · intro u
    change l.x u ∈ _
    have he := abs_lt.mp (hx u)
    constructor <;> linarith only [he.1,he.2]
  · intro u
    change l.y u ∈ _
    have he := abs_le.mp (hy u)
    constructor <;> linarith only [he.1,he.2]
  · intro u
    refine ⟨1/Clear.L (l.y u)^2,one_div_pos.mpr (sq_pos_of_ne_zero (l.off u)),?_⟩
    change -1*(l.V u).2=1/Clear.L (l.y u)^2*(-first.val true (l.x u) (l.y u))
    rw [Tau.first_eq,l.speed,neg_one_mul,mul_neg]
    rfl
  · have he : Null.form₀ l.toLoop (P nx true) (P ny true) = l.turn :=
      funext (fun t => Tau.actual (l.safe hp t) _ _)
    rw [he,l.turn_zero hp]
end Place
end Detect

end
end Quartic77.Upper
