import Quartic77.Upper.Full.Energy
import Quartic77.Upper.Full.ExactAnchor
import Quartic77.Full.FOComplete
import Quartic77.Full.FORealPropagate

/-! Extend the denominator-free certificate to include level zero. -/
namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600
variable {w : ℝ}

theorem samples {P : Table.Box} {T : Table.Label}
    (h : Table.Samples P T) (hp : P.Sized) (hk : Level.LabelBound T.real) (hw : w ∈ wide) :
    Panel P.real T.real w tol := by
  have hu := h.valid hp hk
  refine ⟨hu.order,hu.lam_smooth,hu.A_smooth,hu.F_smooth,fun _ hj => hu.safe hj hw,
    fun _ hj => ((hp.bound hj).ld.real_size hw).val,?_,?_,?_,?_,?_,?_⟩
  · rw [show (10:ℝ)^6 = 1000000 by norm_num]
    exact fun _ hj => ((hp.bound hj).A.real_size hw).val
  · rw [show (10:ℝ)^6 = 1000000 by norm_num]
    exact fun _ hj => ((hp.bound hj).Ad.real_size hw).val
  · rw [show (10:ℝ)^6 = 1000000 by norm_num]
    exact fun _ hj => ((hp.bound hj).Fd.real_size hw).val
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.turn j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.turn_node (u:ℤ) (abs_le.mpr hj) (h u hu).1
    exact (((hp.bound hj).turn).verify le_rfl hn (Level.wide_abs hw)).val
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.gauge j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.gauge_node (u:ℤ) (abs_le.mpr hj) (h u hu).2.1
    exact (((hp.bound hj).gauge).verify le_rfl hn (Level.wide_abs hw)).val
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.score T.real j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.score_node T (u:ℤ) (abs_le.mpr hj) (h u hu).2.2
    exact (((hp.bound hj).score hk).verify le_rfl hn (Level.wide_abs hw)).val

section
open Ends
open MidChord.Poly (wt)
open Level (S Sp)
variable {s t : Summary} {T V : Table.Box} {p : MidChord.Poly.P}

private theorem small (hp : Ends.Small p) (hw : w ∈ wide) : |eval p w| ≤ tol := by
  have hu := Level.wide_abs hw
  have he : (wt p:ℝ)*10^560 ≤ S := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using (Int.cast_le (R:=ℝ)).mpr hp.1
  rw [eval,abs_div,abs_of_pos Sp,tol,div_le_div_iff₀ Sp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (MidChord.Poly.bound p hu) (by positivity)).trans he

theorem edge (hw : w ∈ wide) (a : Ends.Checked s T) (b : Ends.Checked t V)
    (h : T.hi = V.lo) (hv : Ends.Join s t) : Edge w tol T.real V.real := by
  refine ⟨(a.join b h hv).meet,?_,?_⟩
  · change |Level.val T.L 1 w - Level.val V.L (-1) w| ≤ _
    rw [eval_right,eval_left,a.lp,b.lm,←eval_sub]
    exact small hv.1 hw
  · change |Level.val T.A 1 w - Level.val V.A (-1) w| ≤ _
    rw [eval_right,eval_left,a.ap,b.am,←eval_sub]
    exact small hv.2 hw

private theorem closure (hw : w ∈ wide) : |Tab0.box.real.A (-1) w + Tab5.box.real.A 1 w| ≤ tol := by
  change |Level.val Tab0.box.A (-1) w+Level.val Tab5.box.A 1 w| ≤ _
  rw [eval_left,eval_right,Tab0.checked.am,Tab5.checked.ap,←eval_add]
  exact small Tab.oddOK hw

end

theorem three_mem : Tab.tree.Has Tab3.box.real := Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem checked (hw : w ∈ wide) : Checked Tab.tree Tab.label.real w tol := by
  have a := Tab3.tests.valid Tab3.sized Tab.bound
  have hA := Tab3.anchor.energy a hw
  have hv := Tab.tree_valid Tab.valid
    (Tab0.tests.valid Tab0.sized Tab.bound) (Tab1.tests.valid Tab1.sized Tab.bound)
    (Tab2.tests.valid Tab2.sized Tab.bound) a
    (Tab4.tests.valid Tab4.sized Tab.bound) (Tab5.tests.valid Tab5.sized Tab.bound) Tab3.anchor
  refine ⟨H_band hw,by norm_num [tol],hv.count,hv.first,hv.last,?_,?_,
    ⟨Tab3.box.real,0,three_mem,Tab3.anchor.node,hA.val⟩,closure hw⟩
  · intro P hp
    change P=Tab0.box.real ∨ P=Tab1.box.real ∨ P=Tab2.box.real ∨ P=Tab3.box.real ∨
      P=Tab4.box.real ∨ P=Tab5.box.real at hp
    rcases hp with hh|hh|hh|hh|hh|hh <;> subst P
    · exact samples Tab0.tests Tab0.sized Tab.bound hw
    · exact samples Tab1.tests Tab1.sized Tab.bound hw
    · exact samples Tab2.tests Tab2.sized Tab.bound hw
    · exact samples Tab3.tests Tab3.sized Tab.bound hw
    · exact samples Tab4.tests Tab4.sized Tab.bound hw
    · exact samples Tab5.tests Tab5.sized Tab.bound hw
  · exact ⟨trivial,⟨trivial,⟨trivial,⟨trivial,⟨trivial,trivial,
      edge hw Tab4.checked Tab5.checked rfl (by decide +kernel)⟩,
      edge hw Tab3.checked Tab4.checked rfl (by decide +kernel)⟩,
      edge hw Tab2.checked Tab3.checked rfl (by decide +kernel)⟩,
      edge hw Tab1.checked Tab2.checked rfl (by decide +kernel)⟩,
      edge hw Tab0.checked Tab1.checked rfl (by decide +kernel)⟩

def shifted : CertReal.Label := { Tab.label.real with β := fun t => Tab.label.real.β t-Tab.label.real.β 0 }

theorem shifted_zero : shifted.β 0 = 0 := sub_self _

theorem shifted_size (hw : w∈wide) : |shifted.β w| ≤ w/10^31 := by
  have hb : ∀ x∈wide, |deriv Tab.label.real.β x| ≤ 1/10^31 :=
    fun _ hx => (Level.size_at hx Tab.sized.β₀ Tab.sized.β₁).der
  have hs : |Tab.label.real.β w-Tab.label.real.β 0| ≤ (1/10^31)*|w-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => Tab.valid.β_smooth.differentiable (by norm_num) _) hb (convex_Icc _ _)
      (show 0∈wide by norm_num [wide]) hw
  rw [sub_zero,abs_of_nonneg hw.1] at hs
  exact hs.trans_eq (by ring)

theorem shifted_diff (w : ℝ) : |Tab.label.real.β w-shifted.β w| ≤ tol := by
  change |Tab.label.real.β w-(Tab.label.real.β w-Tab.label.real.β 0)| ≤ _
  rw [sub_sub_cancel]
  exact beta_zero

end
end Full77.Upper
