import Quartic77.Flow.CCDenom
import Quartic77.Upper.Chord.BTheta

/-! # Extension of Flow.CCDenom down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
open Set Function Real
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (1/10^4042:ℝ) 6
local notation "D" => Icc (1/(2*10^4037):ℝ) 34
local notation "E" => Ioo (1/10^4037:ℝ) 33

variable {j b : Bool} {s r h : ℝ}

theorem p_size (hr : r ∈ J) (ha : A j b s r ≤ 34) : |p j b s r| ≤ G^17 := by
  have ht := A_tile hr ha
  have hd := A_stretch_deriv (j:=j) (b:=b) (s:=s) hr
  have hp := (P_ctrl j).val.size b _ _ ht
  have hv := (V_ctrl j).val.size b _ _ ht
  refine (Cap77.Geom.plus (Cap77.Geom.prod hp (abs_sin_le_one s))
    (Cap77.Geom.prod (Cap77.Geom.prod hv hd) (abs_cos_le_one s))).trans ?_
  calc
    _ = 10001 * G^16 := by ring
    _ ≤ _ := G_step (le_trans (by norm_num) (G_ge 5 (by decide))) 16

/-- Throughout the stated band of heights, the perturbation cannot reverse the angular flow. -/
theorem denom_lower (hr : r ∈ J) (ha : A j b s r ∈ D) : 1/10^4041 ≤ Denom j b s r := by
  have ht := A_tile hr ha.2
  have he := (Ctrl.rate (j:=j)).val.size b _ _ ht
  have hp := Cap77.Geom.prod he (p_size hr ha.2)
  have hs : tiny * G^17 ≤ 1/10^4043 := by
    have hu := suppressed (m:=17) (n:=1) (by decide)
    rw [pow_one,mul_comm] at hu
    exact hu.trans (one_div_le_one_div_of_le (by positivity) (G_ge 4043 (by decide)))
  unfold Denom
  linarith only [(abs_le.mp (hp.trans hs)).1, A_lower hr ha]

theorem denom_pos (hr : r ∈ J) (ha : A j b s r ∈ D) : 0 < Denom j b s r :=
  lt_of_lt_of_le (by norm_num) (denom_lower hr ha)

private theorem R_height_mem (hh : h ∈ E) : A j b s (R j b s h) ∈ D := by
  rw [A_R hh]
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

theorem R_denom_lower (hh : h ∈ E) : 1/10^4041 ≤ Denom j b s (R j b s h) :=
  denom_lower (Ioo_subset_Icc_self (R_mem hh)) (R_height_mem hh)

theorem R_denom_pos (hh : h ∈ E) : 0 < Denom j b s (R j b s h) :=
  lt_of_lt_of_le (by norm_num) (R_denom_lower hh)

private theorem pw_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    ContDiffAt ℝ 1 (uncurry (p j b)) (s,r) ∧ ContDiffAt ℝ 1 (uncurry (w j b)) (s,r) := by
  let x := fun z : ℝ × ℝ => z.2 * sin z.1
  let y := fun z : ℝ × ℝ => offset j + z.2 * cos z.1
  have hx : ContDiffAt ℝ 1 x (s,r) := by unfold x; fun_prop
  have hy : ContDiffAt ℝ 1 y (s,r) := by unfold y; fun_prop
  have hs : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => sin z.1) (s,r) := by fun_prop
  have hc : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => cos z.1) (s,r) := by fun_prop
  have hm : ContDiff ℝ 1 (stretch b) := (stretch_smooth b).of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv (stretch b)) := (stretch_smooth b).deriv'
  have ht := hm.contDiffAt.comp (s,r) hy
  have hv := hd.contDiffAt.comp (s,r) hy
  have hxy := hx.prodMk ht
  have htile := A_tile hr ha
  have hP := ((P_ctrl j).smooth b _ _ htile).comp
    (f:=fun z => (x z,stretch b (y z))) (s,r) hxy
  have hV := ((V_ctrl j).smooth b _ _ htile).comp
    (f:=fun z => (x z,stretch b (y z))) (s,r) hxy
  exact ⟨(hP.mul hs).add ((hV.mul hv).mul hc),
    ((hP.mul contDiffAt_snd).mul hc).sub (((hV.mul hv).mul contDiffAt_snd).mul hs)⟩

theorem p_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) : ContDiffAt ℝ 1 (uncurry (p j b)) (s,r) :=
  (pw_smooth hr ha).1

theorem w_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) : ContDiffAt ℝ 1 (uncurry (w j b)) (s,r) :=
  (pw_smooth hr ha).2

theorem Num_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    ContDiffAt ℝ 1 (uncurry (Num j b)) (s,r) := by
  have hA := A_smooth hr ha
  exact ((p_smooth hr ha).mul (d1_smooth hA)).sub ((w_smooth hr ha).mul (d2_smooth hA))

theorem Denom_smooth (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    ContDiffAt ℝ 1 (uncurry (Denom j b)) (s,r) := by
  have hA := A_smooth hr ha
  exact (d2_smooth hA).add (contDiffAt_const.mul (p_smooth hr ha))

/-- Joint differentiability with continuous derivatives in angle and height. -/
theorem H_smooth (hh : h ∈ Ioo (1/10^4037:ℝ) 33) :
    ContDiffAt ℝ 1 (uncurry (H j b)) (s,h) := by
  have hr := Ioo_subset_Icc_self (R_mem (j:=j) (b:=b) (s:=s) hh)
  have ha := (R_height_mem (j:=j) (b:=b) (s:=s) hh).2
  have hd := (R_denom_pos (j:=j) (b:=b) (s:=s) hh).ne'
  have hu := (Num_smooth hr ha).div (Denom_smooth hr ha) hd
  exact hu.comp (f:=fun z : ℝ × ℝ => (z.1,R j b z.1 z.2)) (s,h)
    (contDiffAt_fst.prodMk (R_smooth hh))

end
end Center77.Wider
