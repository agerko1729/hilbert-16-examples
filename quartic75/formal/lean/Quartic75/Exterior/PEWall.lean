import Quartic75.Exterior.PEWallIntegral
import Quartic75.Exterior.PEShift

/-! # Uniform comparison of the earlier peak wall and its regular approximation -/
namespace PeakEarly
noncomputable section
open Quartic75 Filter LateChord.ArcSize
open LowChord.Fractions (sl)
open scoped Topology
set_option autoImplicit false
variable {F : ℝ}

private theorem ljet (ht : Good F) : Jet l F 1 2 (10^8) :=
  ⟨(Sizes.idjet (Sizes.lmem ht)).val,deriv l,
    ⟨ht.l_bound,_,ht.l2_bound,ht.l_der2.hasDerivAt⟩,
    ht.eventually.mono fun _ hu => hu.l_der.differentiableAt.hasDerivAt⟩

private theorem qjet (ht : Good F) : Jet (fun u => B u / K u) (l F) (10^4) (10^6) (10^9) := by
  have hl := Sizes.lmem ht
  have hk : K (l F) < 0 := ht.contacts.left.2
  have hi : |(K (l F))⁻¹| ≤ 1 := by
    rw [abs_inv,abs_of_neg hk,←one_div,div_le_one (neg_pos.mpr hk)]
    exact (Locate.kl ⟨ht.left.1.le,ht.left.2.le⟩).1.le
  simp only [div_eq_mul_inv]
  exact ((Sizes.Bjet hl).mul ((Sizes.kjet hl).inv hk.ne hi)).mono (by norm_num) (by norm_num) (by norm_num)

private theorem walljet (ht : Good F) :
    Jet approxWall F ((10^9+10^4)+|sl|+|(Data.g:ℝ)/Ym|) (10^10) (10^32) := by
  have hc := ((part_jet (Sizes.lin ht)).add (qjet ht)).chain (ljet ht)
  have ha : Jet (fun _ => sl) F |sl| 0 0 := Jet.const le_rfl
  have hb : Jet (fun _ => (Data.g:ℝ)/Ym) F |(Data.g:ℝ)/Ym| 0 0 := Jet.const le_rfl
  exact ((hc.sub ha).sub hb).mono le_rfl (by norm_num) (by norm_num)

theorem Good.approxWall_diff (ht : Good F) : DifferentiableAt ℝ approxWall F :=
  (walljet ht).step.d_at
theorem Good.approxWall_der_diff (ht : Good F) : DifferentiableAt ℝ (deriv approxWall) F :=
  (walljet ht).d2_at
theorem Good.approxWall_bound (ht : Good F) : |deriv (deriv approxWall) F| ≤ 10^32 :=
  (walljet ht).second

theorem Window.approxWall_diff (ht : Window F) : DifferentiableAt ℝ approxWall F :=
  ht.good.approxWall_diff
theorem Window.approxWall_der_diff (ht : Window F) : DifferentiableAt ℝ (deriv approxWall) F :=
  ht.good.approxWall_der_diff
theorem Window.approxWall_bound (ht : Window F) : |deriv (deriv approxWall) F| ≤ 10^32 :=
  ht.good.approxWall_bound

theorem Good.wall_has (ht : Good F) :
    HasDerivAt wall (deriv approxWall F-(-regular (r F)*deriv r F)) F := by
  have he : wall =ᶠ[𝓝 F] fun t => approxWall t+sl+(Data.g:ℝ)/Ym-part (r t) :=
    ht.eventually.mono fun _ hu => hu.wall_regular
  exact ((((ht.approxWall_diff.hasDerivAt.add_const sl).add_const ((Data.g:ℝ)/Ym)).sub
    ht.part_has).congr_of_eventuallyEq he)

theorem Window.wall_diff (ht : Window F) : DifferentiableAt ℝ wall F := ht.good.wall_has.differentiableAt

theorem Window.wall_err (ht : Window F) : |wall F + shift F - approxWall F| ≤ 1/10^50 := by
  have hd := abs_le.mp ht.shift_err
  have hp := abs_le.mp ht.good.part_small
  rw [ht.good.wall_regular,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp.1,hp.2]

theorem Window.wall_der_err (ht : Window F) :
    |deriv wall F + deriv shift F - deriv approxWall F| ≤ 1/10^8 := by
  have hd := abs_le.mp ht.shift_der_err
  have hp := abs_le.mp ht.good.part_rate_small
  rw [ht.good.wall_has.deriv,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp.1,hp.2]

#print axioms Window.wall_err
#print axioms Window.wall_der_err
end
end PeakEarly
