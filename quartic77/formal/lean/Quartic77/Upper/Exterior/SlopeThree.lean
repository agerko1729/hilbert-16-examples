import Quartic77.Upper.Exterior.DividedSlope
import Quartic77.Early.Regular

/-!
# Three adjacent pieces of the derivative

The two turn pieces are in squared distance coordinates. Between
the contacts both roots are regular. The density pole is removed
using the equality of the two contact heights.
-/
namespace Lower77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set Filter MeasureTheory
open Low77.Fractions (sl)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F z s : ℝ}
local notation "m" => Chart.m

def mid (F z : ℝ) := D false F z-D true F z
def density (s : ℝ) := Early77.regular s+(Data.g:ℝ)*Q' s/(Q s)^2
def remove (s : ℝ) := edge s-sl*m*Contact.height s

theorem wall_der (hp : 0 < Q s) (hn : K s < 0) (hs : s < Low77.epX false) :
    HasDerivAt remove (density s) s := by
  have h := (Low77.Fractions.exterior_der hp hn).sub
    ((hasDerivAt_const s (Data.g:ℝ)).div (Late77.Wall.qd s) hp.ne')
  have hj := ((Late77.Wall.qd s).log hp.ne').add (((Late77.Wall.kd s).log hn.ne).div_const m)
  apply (h.sub (hj.const_mul (sl*m))).congr_deriv
  rw [density,Early77.regular_eq hp hs,Late77.corrected]
  field_simp [Chart.m_pos.ne']
  ring

theorem wall_cont (hp : 0 < Q s) (hs : s < Low77.epX false) : ContinuousAt density s := by
  have hn := (sub_pos.mpr (hs.trans Low77.ep_order)).ne'
  have hq := (Late77.Wall.qd s).continuousAt
  have hd := (Late77.Wall.qd2 s).continuousAt
  have h := hp.ne'
  have hj := pow_ne_zero 2 h
  unfold density Early77.regular Low77.Fractions.S
  fun_prop (disch := assumption)

theorem Good.edge_integral (ht : Good F) :
    edge (r F)-edge (l F) = ∫ s in l F..r F, density s := by
  have hl := ht.contacts.order.le
  have hc : ContinuousOn density (Icc (l F) (r F)) := fun _ hs =>
    (wall_cont (ht.wall hs).1 (hs.2.trans_lt ht.right)).continuousWithinAt
  symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=remove) (by
    rw [uIcc_of_le hl]; exact fun _ hs => wall_der (ht.wall hs).1 (ht.wall hs).2 (hs.2.trans_lt ht.right))
    (hc.intervalIntegrable_of_Icc hl),remove,remove,ht.contacts.lo,ht.contacts.hi]
  ring

theorem Good.span (ht : Good F) (hz : z ∈ Icc (Z F) (Y F)) : 0 < z ∧ 0 < rad true F z := by
  have hp := ht.contacts.left.1.trans_le hz.1
  exact ⟨hp,(ht.positive hp).mpr ⟨ht.order.1.trans_le hz.1,hz.2.trans_lt ht.order.2.2⟩⟩

theorem Good.u_cont (ht : Good F) : ContinuousOn (D true F) (Icc (Z F) (Y F)) := fun _ hz =>
  ((D_smooth (ht.span hz).1 (ht.span hz).2).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem Good.w_cont (ht : Good F) (hs : Safe F) : ContinuousOn (D false F) (Icc (Z F) (Y F)) :=
  fun _ hz => ((D_smooth (ht.span hz).1 (hs _ hz)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem reg (ht : Good F) : LateChord.Leibniz.Regular Z Y (f true) F :=
  ⟨ht.z_smooth.of_le (by norm_num),ht.y_smooth.of_le (by norm_num),ht.order.2.1.le,
    fun _ hz => (f_smooth (ht.span hz).1 (ht.span hz).2).of_le (by norm_num)⟩

private theorem gap (ht : Good F) :
    Arc.arc false Y F-Arc.arc false Z F = ∫ z in Z F..Y F, f true F z := by
  change (∫ z in b F..Y F, uD F z)-(∫ z in b F..Z F, uD F z) = ∫ z in Z F..Y F, uD F z
  have hu {x : ℝ} (hx : 0 < x) := Peak77.Nominal.uD_cont F hx
  have hp := ht.turns.pos.trans ht.turns.order
  have hl : 0 < Z F := ht.contacts.left.1
  have hr : 0 < Y F := ht.contacts.right.1
  rw [Peak77.Nominal.prim_diff hu hp hr,Peak77.Nominal.prim_diff hu hp hl,
    Peak77.Nominal.prim_diff hu hl hr]
  ring

theorem Good.middle (ht : Good F) :
    Arc.J (b F) (Y F)-Arc.J (b F) (Z F) = ∫ z in Z F..Y F, D true F z := by
  have he := LateChord.Leibniz.hasDerivAt (ht.near.mono (fun _ h => reg h))
  have ha := (ht.markY.arc_der false).sub (ht.markZ.arc_der false)
  have eq : Arc.arc false Y-Arc.arc false Z =ᶠ[𝓝 F] (fun t => ∫ z in Z t..Y t, f true t z) :=
    ht.near.mono fun _ h => gap h
  have hd := ha.unique (he.congr_of_eventuallyEq eq)
  have hl := ht.order.2.1.le
  have hp : ContinuousOn (f true F) (Icc (Z F) (Y F)) := fun _ hz =>
    (Peak77.Nominal.uD_cont F (ht.span hz).1).continuousWithinAt
  have hi : (∫ z in Z F..Y F, Cap75.d1 (f true) F z) = (∫ z in Z F..Y F, -m*(D true F z+f true F z)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro z hz
    rw [f_der (ht.span hz).1 (ht.span hz).2]
    simp only [sign,if_true]
    ring
  unfold LateChord.Leibniz.integral at hd
  rw [hi,intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (ht.u_cont.intervalIntegrable_of_Icc hl) (hp.intervalIntegrable_of_Icc hl),←gap ht] at hd
  simp only [Arc.endpt,Bool.false_eq_true,if_false] at hd
  apply mul_left_cancel₀ Chart.m_pos.ne'
  linarith only [hd]

theorem Good.S_eq (ht : Good F) (hs : Safe F) :
    S F (Z F) = (∫ s in l F..r F, density s) + (∫ z in Z F..Y F, mid F z) -
      2*Arc.J (a F) (Z F)+2*Arc.J (b F) (Y F) := by
  unfold S Urate Wrate mid
  rw [ht.edge_integral,intervalIntegral.integral_sub
    ((ht.w_cont hs).intervalIntegrable_of_Icc ht.order.2.1.le)
    (ht.u_cont.intervalIntegrable_of_Icc ht.order.2.1.le),←ht.middle]
  ring

end
end Lower77
