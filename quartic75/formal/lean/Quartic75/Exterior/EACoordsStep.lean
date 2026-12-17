import Quartic75.Exterior.EACoords
import Quartic75.Exterior.EACtrlBound

/-! # Two derivatives of the radial transition at the cutoff -/
namespace Annular75.Coords
open Function
noncomputable section
set_option autoImplicit false
variable {j : Bool}

private def mstep (w : ℝ) := max (step w) 0
private def T (w : ℝ) := stretch false (step w)
private def T1 (w : ℝ) := 3*(mstep w)^2*(1/(M-cut))
private def T2 (w : ℝ) := 6*mstep w*((1/(M-cut))^2)

private lemma step_der (w : ℝ) : HasDerivAt step (1/(M-cut)) w :=
  ((hasDerivAt_id' w).sub_const cut).div_const (M-cut)

private lemma dT (w : ℝ) : HasDerivAt T (T1 w) w :=
  (Cap75.Wall.nominal_D (step w)).comp w (step_der w)

private lemma dT1 (w : ℝ) : HasDerivAt T1 (T2 w) w := by
  apply (((Cap75.Wall.nominal_DD (step w)).comp w (step_der w)).mul_const (1/(M-cut))).congr_deriv
  unfold T2 mstep
  ring

private lemma mstep_val : Val j (fun _ w _ => mstep w) 100 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro b w u ht
    rw [mstep,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((step_le (tile_strip ht).2).trans (by norm_num)) (by norm_num)
  · intro b b' x y u v hx hu
    have h := abs_max_sub_max_le_abs (step x) (step u) 0
    rw [show step x-step u = (500/7)*(x-u) by unfold step M cut; ring,
      abs_mul,abs_of_pos (by norm_num : 0 < (500:ℝ)/7)] at h
    exact h.trans (by linarith only [tiny_pos,abs_nonneg (x-u),abs_nonneg (y-v)])

private lemma T_val : Val j (fun _ w _ => T w) (10^10) := by
  have h := mstep_val (j:=j)
  apply (((h.mul h).mul h).mono (by norm_num)).congr
  intro b x t ht
  change mstep x * mstep x * mstep x = (mstep x)^3
  ring

private lemma T1_val : Val j (fun _ w _ => T1 w) (10^10) := by
  have h := mstep_val (j:=j)
  have h1 : Val j (fun _ _ _ => 3) 3 := Val.const (by norm_num)
  have h2 : Val j (fun _ _ _ => 1/(M-cut)) 100 := Val.const (by norm_num [M,cut])
  unfold T1
  simp only [pow_two]
  exact ((h1.mul (h.mul h)).mul h2).mono (by norm_num)

private lemma T2_val : Val j (fun _ w _ => T2 w) (10^10) := by
  have h := mstep_val (j:=j)
  have h1 : Val j (fun _ _ _ => 6) 6 := Val.const (by norm_num)
  have h2 : Val j (fun _ _ _ => (1/(M-cut))^2) (10^4) := Val.const (by norm_num [M,cut])
  exact ((h1.mul h).mul h2).mono (by norm_num)

theorem step_est (j : Bool) : Bound j (fun _ w _ => stretch false (step w)) 10 := by
  have hs : ContDiff ℝ 2 (fun v : ℝ × ℝ => T v.1) :=
    (stretch_smooth false).comp (show ContDiff ℝ 2 (fun v : ℝ × ℝ => step v.1) by unfold step; fun_prop)
  let f : FN := fun _ w _ => T w
  let f1 : FN := fun _ w _ => T1 w
  have he : (fun b => d1 (f b)) = f1 := by funext b x t; exact (dT x).deriv
  have he' : (fun b => d1 (f1 b)) = (fun _ w _ => T2 w) := by funext b x t; exact (dT1 x).deriv
  have hz : (fun b => d2 (f b)) = (fun _ _ _ => 0) := by funext b x t; simp [d2,f]
  have hz' : (fun b => d2 (f1 b)) = (fun _ _ _ => 0) := by funext b x t; simp [d2,f1]
  have h0 : Ctrl j (fun _ _ _ => 0) (10^10) := Ctrl.const (by norm_num)
  have hh : Ctrl j f (10^10) :=
    ⟨fun _ _ _ _ => hs.contDiffAt.of_le (by norm_num),T_val,by rw [he]; exact T1_val,by rw [hz]; exact h0.val⟩
  have hd : Ctrl j f1 (10^10) := by
    refine ⟨fun b w u _ => ?_,T1_val,by rw [he']; exact T2_val,by rw [hz']; exact h0.val⟩
    rw [← he]
    exact d1_smooth hs.contDiffAt
  have ht : Ctrl2 j f (10^10) :=
    ⟨fun _ _ _ _ => hs.contDiffAt,hh,by rw [he]; exact hd,by rw [hz]; exact h0⟩
  exact Bound.of_ctrl ht

end
end Annular75.Coords
