import Quartic77.Upper.Exterior.Minor
import Quartic77.Upper.Exterior.SlopeRise

/-! # Propagating the sign of the small lower segment downwards -/
namespace Lower77
open Quartic77.Fixed Set Filter Box.Stack
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F x y : ℝ}
local notation "m" => Chart.m
local notation "I" => Peak77.Scalar.strip false

def capMass (F : ℝ) := pot (l F)-pot (r F) +
  Arc.arc false Y F-Arc.arc false Z F-Wmass F

theorem Good.cap_eq (ht : Good F) : cap F = capMass F := by
  have hp := ht.turns.pos.trans ht.turns.order
  have hl : 0 < Z F := ht.contacts.left.1
  have hr : 0 < Y F := ht.contacts.right.1
  rw [cap,ht.contacts.minor_eq]
  change pot (l F)-pot (r F)+(∫ z in Z F..Y F, endflux F z) =
    pot (l F)-pot (r F)+(∫ z in b F..Y F, uD F z)-(∫ z in b F..Z F, uD F z)-
      (∫ z in Z F..Y F, wD F z)
  have hu {x : ℝ} (hx : 0 < x) := Peak77.Nominal.uD_cont F hx
  rw [Peak77.Nominal.flux_int F hl hr,Peak77.Nominal.prim_diff hu hp hr,
    Peak77.Nominal.prim_diff hu hp hl,Peak77.Nominal.prim_diff hu hl hr]
  ring

theorem cap_der (hh : h F ∈ I) : HasDerivAt cap (m*(target false F-cap F)) F := by
  obtain ⟨ht,hs⟩ := nearby hh
  have hd := ((((ht.left_der.sub ht.right_der).add (ht.markY.arc_der false)).sub
    (ht.markZ.arc_der false)).sub (ht.w_der hs))
  have he : cap =ᶠ[𝓝 F] capMass := ht.near.mono fun _ p => p.cap_eq
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [ht.cap_eq]
  have hf : f true = uD := rfl
  simp only [capMass,target,Arc.endpt,Bool.false_eq_true,if_false,endflux,hf,←ht.middle]
  ring

def capValue (F : ℝ) := Real.exp (m*F)*(cap F-Rise.dev)

theorem cap_value_der (hh : h F ∈ I) :
    HasDerivAt capValue (m*Real.exp (m*F)*(target false F-Rise.dev)) F := by
  apply (((hasDerivAt_const_mul m (x:=F)).exp).mul ((cap_der hh).sub_const Rise.dev)).congr_deriv
  ring

theorem propagate (hx : h x ∈ I) (hy : h y ∈ I) (ho : x ≤ y) (hm : Rise.dev < cap y)
    (he : ∀ t ∈ Icc x y, target false t ≤ -Rise.dev) : Rise.dev < cap x := by
  have ht {s : ℝ} (hs : s ∈ Icc x y) := cap_value_der (Rise.within hx hy hs)
  have ha : AntitoneOn capValue (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun _ hv => (ht hv).continuousAt.continuousWithinAt)
      (fun _ hv => (ht (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_
    intro t hv
    rw [(ht (interior_subset hv)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos Chart.m_pos (Real.exp_pos _)).le
      (by linarith only [he t (interior_subset hv),Rise.dev_pos])
  have hp : 0 < capValue y := mul_pos (Real.exp_pos _) (sub_pos.mpr hm)
  have hu := hp.trans_le (ha ⟨le_rfl,ho⟩ ⟨ho,le_rfl⟩ ho)
  exact sub_pos.mp (pos_of_mul_pos_right hu (Real.exp_pos _).le)

end
end Lower77
