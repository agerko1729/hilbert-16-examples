import Quartic75.Exterior.PEEllipseAxis
import Quartic75.Exterior.PEMass
import Quartic75.Exterior.PEContactBase
import Quartic75.Exterior.EPNominalArc

/-! # The positions and weights of the endpoint terms -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

open Peak75.Nominal (kAt_eq axis_eq)
variable {F : ℝ}

lemma Ym_bounds : 919/1000 < Ym ∧ Ym < 9201/10000 :=
  Locate.qr ⟨sub_le_self _ (by norm_num),le_rfl⟩

lemma Yp_bounds : 115/1000 < Yp ∧ Yp < 116/1000 := by
  rw [Yp,LowChord.Q_eq]
  change 115/1000 < 1-d^2-(epX true)^2 ∧ 1-d^2-(epX true)^2 < 116/1000
  constructor <;> nlinarith only [LowChord.ep_right.1,LowChord.ep_right.2,Peak75.d_sharp.1,Peak75.d_sharp.2]

lemma Good.crest_gt (ht : Good F) : Ym < b F := (Ym_bounds.2.trans Locate.crest.1).trans ht.crest.1

lemma Good.yr_gt (ht : Good F) : Y F < Ym := by
  rw [Ym,Y,LowChord.Q_eq,LowChord.Q_eq]
  nlinarith only [ht.right.2,LowChord.ep_left.2]

lemma Good.kAt_Z (ht : Good F) : kAt F (Z F) = -K (l F) :=
  kAt_eq ht.contacts.left.2 ht.contacts.lo
lemma Good.kAt_Y (ht : Good F) : kAt F (Y F) = -K (r F) :=
  kAt_eq ht.contacts.right.2 ht.contacts.hi
lemma Good.uAbs_Z (ht : Good F) : uAbs F (Z F) = |wallU (l F)| :=
  (axis_eq ht.contacts.left.2 ht.contacts.lo).1
lemma Good.uAbs_Y (ht : Good F) : uAbs F (Y F) = |wallU (r F)| :=
  (axis_eq ht.contacts.right.2 ht.contacts.hi).1

lemma Good.wallU_l (ht : Good F) : 3/10 ≤ |wallU (l F)| := by
  rw [show wallU (l F) = c*l F+e*d by unfold wallU Aux.U c e d; ring]
  apply le_trans _ (neg_le_abs _)
  nlinarith only [Peak75.c_bounds.1,ht.left.2,Peak75.d_bounds.1,Peak75.d_bounds.2,Peak75.e_bounds.2]

lemma Good.wallU_r (ht : Good F) : 1/100 ≤ |wallU (r F)| := by
  rw [show wallU (r F) = c*r F+e*d by unfold wallU Aux.U c e d; ring]
  apply le_trans _ (neg_le_abs _)
  have hh := ht.right.2.trans_le LowChord.ep_left.2
  nlinarith only [Peak75.c_bounds.1,hh,Peak75.d_bounds.1,Peak75.d_bounds.2,Peak75.e_bounds.2]

lemma weight_eq {z : ℝ} (F : ℝ) (hz : 0 < z) : z^Chart.m*kAt F z = weight F := by
  rw [Real.rpow_def_of_pos hz,kAt,weight,←Real.exp_add]
  congr 1
  ring

lemma Good.Zp (ht : Good F) : 0 < Z F := ht.turns.pos.trans ht.lower
lemma Good.ZY (ht : Good F) : Z F < Y F := by linarith only [ht.zl,ht.yr]
lemma Good.Y_pos (ht : Good F) : 0 < Y F := ht.Zp.trans ht.ZY


end
end PeakEarly
