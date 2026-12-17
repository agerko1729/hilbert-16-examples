import Quartic75.Medium.LNTheta
import Quartic75.Medium.LNFormCtrl

/-! # Positivity and smoothness of the reduced angular equation -/

namespace Mid75
open Set Function Real
noncomputable section
set_option autoImplicit false

variable {b : Bool} {s r h : ℝ}

theorem p_size (hr : r ∈ Icc (1/100:ℝ) 19) : |p b s r| ≤ 10^59 := by
  have ht := A_tile (b:=b) (s:=s) hr
  have hd := A_stretch_deriv (b:=b) (s:=s) hr
  have hp := P_ctrl_small.val.size b _ _ ht
  have hv := V_ctrl_small.val.size b _ _ ht
  exact (Geom.plus (Geom.prod hp (abs_sin_le_one s))
    (Geom.prod (Geom.prod hv hd) (abs_cos_le_one s))).trans (by norm_num)

/-- On the radial annulus the perturbation cannot reverse the angular flow. -/
theorem denom_lower (hr : r ∈ Icc (1/100:ℝ) 19) : 1/10^7 ≤ Denom b s r := by
  have ht := A_tile (b:=b) (s:=s) hr
  have he := (Ctrl.rate.val.size b _ _ ht).trans (tiny_le 68 (by decide))
  have hp := Geom.prod he (p_size (b:=b) (s:=s) hr)
  unfold Denom
  linarith only [(abs_le.mp hp).1, A_lower (b:=b) (s:=s) hr]

theorem denom_pos (hr : r ∈ Icc (1/100:ℝ) 19) : 0 < Denom b s r :=
  lt_of_lt_of_le (by norm_num) (denom_lower hr)

private theorem pw_smooth (hr : r ∈ Icc (1/100:ℝ) 19) :
    ContDiffAt ℝ 1 (uncurry (p b)) (s,r) ∧ ContDiffAt ℝ 1 (uncurry (w b)) (s,r) := by
  let x := fun z : ℝ × ℝ => z.2 * sin z.1
  let y := fun z : ℝ × ℝ => z.2 * cos z.1
  have hx : ContDiffAt ℝ 1 x (s,r) := by unfold x; fun_prop
  have hy : ContDiffAt ℝ 1 y (s,r) := by unfold y; fun_prop
  have hs : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => sin z.1) (s,r) := by fun_prop
  have hc : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => cos z.1) (s,r) := by fun_prop
  have hm : ContDiff ℝ 1 (stretch b) := (stretch_smooth b).of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv (stretch b)) := (stretch_smooth b).deriv'
  have ht := hm.contDiffAt.comp (s,r) hy
  have hv := hd.contDiffAt.comp (s,r) hy
  have hxy := hx.prodMk ht
  have htile := A_tile (b:=b) (s:=s) hr
  have hP := (P_ctrl_small.smooth b _ _ htile).comp
    (f:=fun z => (x z,stretch b (y z))) (s,r) hxy
  have hV := (V_ctrl_small.smooth b _ _ htile).comp
    (f:=fun z => (x z,stretch b (y z))) (s,r) hxy
  exact ⟨(hP.mul hs).add ((hV.mul hv).mul hc),
    ((hP.mul contDiffAt_snd).mul hc).sub (((hV.mul hv).mul contDiffAt_snd).mul hs)⟩

theorem p_smooth (hr : r ∈ Icc (1/100:ℝ) 19) : ContDiffAt ℝ 1 (uncurry (p b)) (s,r) :=
  (pw_smooth hr).1

theorem w_smooth (hr : r ∈ Icc (1/100:ℝ) 19) : ContDiffAt ℝ 1 (uncurry (w b)) (s,r) :=
  (pw_smooth hr).2

theorem Num_smooth (hr : r ∈ Icc (1/100:ℝ) 19) :
    ContDiffAt ℝ 1 (uncurry (Num b)) (s,r) := by
  have ha := A_smooth (b:=b) (s:=s) hr
  exact ((p_smooth hr).mul (d1_smooth ha)).sub ((w_smooth hr).mul (d2_smooth ha))

theorem Denom_smooth (hr : r ∈ Icc (1/100:ℝ) 19) :
    ContDiffAt ℝ 1 (uncurry (Denom b)) (s,r) := by
  have ha := A_smooth (b:=b) (s:=s) hr
  exact (d2_smooth ha).add (contDiffAt_const.mul (p_smooth hr))

/-- Joint differentiability with continuous derivatives in angle and height. -/
theorem H_smooth (hh : h ∈ Ioo (1/1000:ℝ) 40) :
    ContDiffAt ℝ 1 (uncurry (H b)) (s,h) := by
  have hr := Ioo_subset_Icc_self (R_mem (b:=b) (s:=s) hh)
  have hd := (denom_pos (b:=b) (s:=s) hr).ne'
  have hu := (Num_smooth (b:=b) (s:=s) hr).div (Denom_smooth (b:=b) (s:=s) hr) hd
  exact hu.comp (f:=fun z : ℝ × ℝ => (z.1,R b z.1 z.2)) (s,h)
    (contDiffAt_fst.prodMk (R_smooth hh))

#print axioms denom_lower
#print axioms H_smooth

end
end Mid75
