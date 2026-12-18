import Quartic77.Upper.Full.BridgePanel
import Quartic77.Upper.Full.BridgeJoin
import Quartic77.Upper.Full.Denominator

namespace Full77.Upper
open CertReal Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 620
set_option maxRecDepth 8192
variable {w : ℝ}

theorem bridge_checked (hw : w ∈ bridge) : Checked Tab.tree Tab.label.real w (slack w) := by
  have a := Tab3.tests.valid Tab3.sized Tab.bound
  have hr : w∈Icc (0:ℝ) w := ⟨zero_le_one.trans hw.1,le_rfl⟩
  have hv := Tab.tree_valid Tab.valid
    (Tab0.tests.valid Tab0.sized Tab.bound) (Tab1.tests.valid Tab1.sized Tab.bound)
    (Tab2.tests.valid Tab2.sized Tab.bound) a
    (Tab4.tests.valid Tab4.sized Tab.bound) (Tab5.tests.valid Tab5.sized Tab.bound) Tab3.anchor
  refine ⟨bridge_band hw,(slack_bounds hw).2.trans (by norm_num),hv.count,hv.first,hv.last,?_,?_,
    ⟨Tab3.box.real,0,three_mem,Tab3.anchor.node,extended_anchor hw⟩,bridge_closure hw⟩
  · intro P hp
    change P=Tab0.box.real ∨ P=Tab1.box.real ∨ P=Tab2.box.real ∨ P=Tab3.box.real ∨
      P=Tab4.box.real ∨ P=Tab5.box.real at hp
    rcases hp with hh|hh|hh|hh|hh|hh <;> subst P
    · exact extended_panel Tab0.tests Tab0.sized Tab.bound hw hr
    · exact extended_panel Tab1.tests Tab1.sized Tab.bound hw hr
    · exact extended_panel Tab2.tests Tab2.sized Tab.bound hw hr
    · exact extended_panel Tab3.tests Tab3.sized Tab.bound hw hr
    · exact extended_panel Tab4.tests Tab4.sized Tab.bound hw hr
    · exact extended_panel Tab5.tests Tab5.sized Tab.bound hw hr
  · exact ⟨trivial,⟨trivial,⟨trivial,⟨trivial,⟨trivial,trivial,
      bridge_edge hw Tab4.checked Tab5.checked rfl (by decide +kernel)⟩,
      bridge_edge hw Tab3.checked Tab4.checked rfl (by decide +kernel)⟩,
      bridge_edge hw Tab2.checked Tab3.checked rfl (by decide +kernel)⟩,
      bridge_edge hw Tab1.checked Tab2.checked rfl (by decide +kernel)⟩,
      bridge_edge hw Tab0.checked Tab1.checked rfl (by decide +kernel)⟩


lemma at_bridge {f : ℝ → ℝ} {M : ℝ} (h : Level.Major f M) (hw : w∈bridge) :
    |f w-f 0| ≤ 2/10^18*M := by
  obtain ⟨g,hg,he⟩ := h.diff (x:=0) (by norm_num)
  have hp := zero_le_one.trans hw.1
  have hb := hg.size (bridge_range hw ⟨hp,le_rfl⟩)
  have hu := mul_le_mul hw.2 hb (abs_nonneg _) (by positivity)
  rw [he w,add_sub_cancel_left,sub_zero,abs_mul,abs_of_nonneg hp]
  exact hu.trans_eq (by unfold Level.R;ring)

lemma bridge_beta (hw : w∈bridge) : |shifted.β w| ≤ 2/10^18 := by
  exact (at_bridge Tab.bound.β hw).trans (by norm_num)

lemma bridge_rho (hw : w∈bridge) : 1/10^17 ≤ shifted.ρ w := by
  have h : 1/10^16 ≤ Tab.label.real.ρ 0 :=
    Level.lower_at (p:=Tab.label.ρ) (D:=16) (by norm_num [wide]) (by decide +kernel)
  have hb := at_bridge Tab.bound.ρ hw
  change _ ≤ Tab.label.real.ρ w
  linarith only [h,(abs_le.mp hb).1]

lemma bridge_coupled (hw : w∈bridge) : Couple Tab.label.real shifted w (slack w) := by
  have hv := bridge_range hw ⟨zero_le_one.trans hw.1,le_rfl⟩
  have ha := Tab.bound.V.size hv
  have hb := Tab.bound.ρ.size hv
  have hc : |w| ≤ 10^10 := (abs_of_nonneg (zero_le_one.trans hw.1)).le.trans hw.2
  refine ⟨rfl,rfl,rfl,(shifted_diff w).trans ?_,Tab.bound.β.size hv,
    (Tab.bound.b.size hv).trans (by norm_num),?_,?_⟩
  · exact (show tol ≤ 1/10^462 by norm_num [tol]).trans (slack_bounds hw).1
  · exact (ArcSize.prod (ArcSize.prod hc ha) hb).trans (by norm_num)
  · exact (ArcSize.prod hc (ArcSize.prod hb hb)).trans (by norm_num)

theorem bridge_interior (hw : w∈bridge) : Interior shifted w := by
  have hp := zero_lt_one.trans_le hw.1
  exact ⟨⟨by rw [H_eq];positivity,bridge_band hw⟩,hp,
    lt_of_lt_of_le (by positivity) (bridge_rho hw), (bridge_beta hw).trans_lt (by norm_num)⟩

theorem bridge_error (hw : w∈bridge) {P : Box} (hP : Tab.tree.Has P) {j : ℝ} (hj : j∈span) :
    |scoreDiff P shifted j w| ≤ w^10/10^330 := by
  have hg := bridge_checked hw
  have hi := bridge_interior hw
  have hb := bridge_beta hw
  have hd : (shifted.β w)^2 ≤ w/10^35 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at he
    linarith only [he,hw.1]
  have ht := den_lower ((hg.panel _ hP).order.t_mem hj) hi (bridge_rho hw) (hb.trans (by norm_num)) hd
  have hp := zero_lt_one.trans_le hw.1
  have hu : w^2/10^73 ≤ scoreDen P shifted j w := by
    have he := pow_le_pow_left₀ hp.le (le_add_of_nonneg_right (sq_nonneg (P.t j))) 2
    linarith only [ht,he]
  have hN : 0 ≤ scoreDen P shifted j w := (by positivity : 0 ≤ w^2/10^73).trans hu
  have he := hg.score (bridge_coupled hw) hP hj
  rw [←hi.score_eq,abs_mul,abs_of_nonneg hN,slack] at he
  have hh := (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans he
  exact le_of_mul_le_mul_left (by linarith only [hh] :
    w^2 * |scoreDiff P shifted j w| ≤ w^2*(w^10/10^330)) (sq_pos_of_pos hp)

end
end Full77.Upper
