import Quartic75.Medium.MCIntegrandBase

/-! # Smoothness of the reduced chord differential -/
namespace MidChord
open Quartic75 Dyadic Function
noncomputable section
set_option autoImplicit false

variable {x b : ℝ}

private theorem smooth_Q : ContDiff ℝ 2 Q := by
  unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
  fun_prop

private theorem smooth_K : ContDiff ℝ 2 K := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
  fun_prop

theorem k_smooth (hx : x ∈ domain) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry k) (x,b) := by
  have hf : ContDiffAt ℝ 2 f b :=
    (smooth_Q.contDiffAt.log (Q_pos (right_sub hb)).ne').add
      ((smooth_K.contDiffAt.log (K_pos (right_sub hb)).ne').div_const Chart.m)
  have hq := smooth_Q.contDiffAt.log (Q_pos hx).ne'
  exact (contDiffAt_const.mul ((hf.comp (x,b) contDiffAt_snd).sub
    (hq.comp (x,b) contDiffAt_fst))).exp

theorem u_smooth (hx : x ∈ domain) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry u) (x,b) := by
  have hq := smooth_Q.comp (show ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) by fun_prop)
  have h : ContDiffAt ℝ 2 (uncurry Dens.U) (x,b) :=
    (((contDiffAt_const.mul (contDiffAt_const.sub hq.contDiffAt)).sub contDiffAt_const).add
      (k_smooth hx hb)).div_const _
  exact h.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (Dens.U_range hx hb).1))

theorem w_smooth (hx : x ∈ domain) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry w) (x,b) := by
  have hq := smooth_Q.comp (show ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) by fun_prop)
  have h : ContDiffAt ℝ 2 (uncurry Dens.W) (x,b) :=
    ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hq.contDiffAt))).sub
      (k_smooth hx hb)).div_const _
  exact (h.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (Dens.W_range hx hb).1))).neg

private theorem dz_smooth {z l U W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hz : ContDiffAt ℝ 2 z p) (hl : ContDiffAt ℝ 2 l p)
    (hu : ContDiffAt ℝ 2 U p) (hw : ContDiffAt ℝ 2 W p) (hz0 : z p ≠ 0) (hl0 : l p ≠ 0) :
    ContDiffAt ℝ 2 (fun t => ChordForm.dzCoeff (z t) (l t) (U t) (W t)) p := by
  unfold ChordForm.dzCoeff ChordForm.H₁ ChordForm.H₂ ChordForm.H
  fun_prop (disch := positivity)

theorem R_smooth (hx : x ∈ domain) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry R) (x,b) := by
  have hq := (Q_pos hx).ne'
  have hk := (K_pos hx).ne'
  have hl : k x b ≠ 0 := (Real.exp_pos _).ne'
  have hm := Chart.m_pos.ne'
  have q := smooth_Q
  have l := smooth_K
  have hdf : ContDiffAt ℝ 2 df x := by
    unfold df
    fun_prop (disch := positivity)
  have hwf : ContDiffAt ℝ 2 ChordForm.wallF x := by
    change ContDiffAt ℝ 2 (fun y : ℝ =>
      (Chart.m*(ChordForm.E (Q y) (ChordForm.wallU y) (ChordForm.wallW y) -
        Data.g*K y)-Aux.T y)/(Q y*K y)) x
    unfold ChordForm.E ChordForm.wallU ChordForm.wallW Aux.A1 Aux.A2 Aux.T Aux.U Aux.W
    fun_prop (disch := positivity)
  have hq' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Q p.1) (x,b) := by fun_prop
  have hk' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => K p.1) (x,b) := by fun_prop
  have hu' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ChordForm.wallU p.1) (x,b) := by
    unfold ChordForm.wallU Aux.U; fun_prop
  have hw' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ChordForm.wallW p.1) (x,b) := by
    unfold ChordForm.wallW Aux.W; fun_prop
  have hs := dz_smooth hq' hk' hu' hw' hq hk
  have ht := dz_smooth hq' (k_smooth hx hb) (u_smooth hx hb) (w_smooth hx hb) hq hl
  exact ((hwf.mul hdf).comp (x,b) contDiffAt_fst).add ((hs.sub ht).mul
    (contDiffAt_const.mul contDiffAt_fst))

end
end MidChord
