import Quartic75.Exterior.PEBodyAxis
import Quartic75.Exterior.PEContactBounds

/-! # The endpoints of the normalized peak integrals -/
namespace PeakEarly.Body
open LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F : ℝ} {v : ℝ → ℝ}

theorem axis_a (h : Good F) : Axis a F := by
  have hu : a F ≤ 1 := by linarith only [h.lower,h.zl]
  have hj : Jet a F 1 2 (10^8) :=
    ⟨(abs_of_pos h.turns.pos).le.trans hu,deriv a,
      ⟨h.a_bound,_,h.a2_bound,h.a_der2.hasDerivAt⟩,
      h.eventually.mono fun _ ht => ht.a_der.differentiableAt.hasDerivAt⟩
  exact ⟨le_rfl,hu,hj.mono le_rfl (by norm_num) (by norm_num),h.a_smooth⟩

private lemma qaxis (h : Good F) (hl : a F ≤ Q (v F)) (hu : Q (v F) ≤ 1)
    (hv : Jet v F 1 2 (10^8)) (hs : ContDiffAt ℝ 2 v F) : Axis (fun x => Q (v x)) F := by
  have he : (fun x => Q (v x)) = fun x => 1-d^2-(v x)^2 := funext fun _ => LowChord.Q_eq _
  have hb : |1-d^2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [Peak75.d_bounds.1,Peak75.d_bounds.2]
  have hj := (Jet.const hb).sub hv.sq
  refine ⟨hl,hu,⟨(abs_of_pos (h.turns.pos.trans_le hl)).le.trans hu,?_⟩,?_⟩
  · rw [he]
    exact (hj.mono le_rfl (by norm_num) (by norm_num)).der
  · rw [he]
    exact contDiffAt_const.sub (hs.pow 2)

theorem axis_Z (h : Good F) : Axis Z F := by
  have hv : |l F| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.left.1,h.left.2]
  have hj : Jet l F 1 2 (10^8) := ⟨hv,deriv l,
    ⟨h.l_bound,_,h.l2_bound,h.l_der2.hasDerivAt⟩,
    h.eventually.mono fun _ ht => ht.l_der.differentiableAt.hasDerivAt⟩
  exact qaxis h h.lower.le (show Z F ≤ 1 by linarith only [h.zl]) hj h.l_smooth

theorem axis_Y (h : Good F) : Axis Y F := by
  have hv : |r F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [h.right.1,h.right.2,LowChord.ep_left.1,LowChord.ep_left.2]
  have hj : Jet r F 1 2 (10^8) := ⟨hv,deriv r,
    ⟨h.r_bound.trans (by norm_num),_,h.r2_bound,h.r_der2.hasDerivAt⟩,
    h.eventually.mono fun _ ht => ht.r_der.differentiableAt.hasDerivAt⟩
  exact qaxis h (h.lower.trans h.ZY).le (show Y F ≤ 1 by linarith only [h.yr_gt,Ym_bounds.2])
    hj h.r_smooth

theorem axis_M (h : Good F) : Axis (fun _ => Ym) F := by
  have hi : Ym ≤ 1 := by linarith only [Ym_bounds.2]
  have hv : |Ym| ≤ 1 := (abs_of_pos (h.Zp.trans (h.ZY.trans h.yr_gt))).le.trans hi
  exact ⟨(h.lower.trans (h.ZY.trans h.yr_gt)).le,hi,
    (Jet.const hv).mono le_rfl (by norm_num) (by norm_num),contDiffAt_const⟩

end
end PeakEarly.Body
