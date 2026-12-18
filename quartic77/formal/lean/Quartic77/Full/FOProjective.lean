import Quartic77.Full.FOProjectiveBase

/-! # Regularity of the rational density and cancellation of the constant subtraction -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function MeasureTheory
set_option autoImplicit false
variable {h : ℝ}

theorem h_pos (hh : h ∈ strip) : 0 < h := lt_trans (by norm_num) hh.1

theorem Rays.Regular.pair_smooth {r : Rays} (G : r.Regular) (t : ℝ) (hh : h ∈ strip)
    (hp : h ≤ d+r.y t h ∧ h ≤ d-r.y t h) {v : ℝ → ℝ → ℝ} (hv : ContDiffAt ℝ 1 (uncurry v) (t,h)) :
    ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.pair p.1 p.2 (v p.1 p.2)) (t,h) := by
  have hb := strip_band hh
  have hq := G.shift_one t hb
  have hn := G.n_one t hb false
  have ha := G.te_one t hb
  have ho := G.tor_one t hb
  have hy : ContDiffAt ℝ 1 (uncurry r.y) (t,h) := (G.y_smooth t hb).of_le (by norm_num)
  have hd := G.dy_one t hb false
  have hu : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.common p.1 p.2 (v p.1 p.2)) (t,h) :=
    contDiffAt_const.mul (((G.corr_one t hb false).add (((contDiffAt_const.mul hv).sub hq).mul hn)).add
      ((hq.mul (G.cur_one t hb)).div_const _))
  exact (hu.add ((((ha.add ho).sub hv).mul hd).div (contDiffAt_const.add hy) ((h_pos hh).trans_le hp.1).ne')).sub
    ((((ha.sub ho).add hv).mul hd).div (contDiffAt_const.sub hy) ((h_pos hh).trans_le hp.2).ne')

theorem density_smooth (t : ℝ) (hh : h ∈ strip) : ContDiffAt ℝ 1 (uncurry density) (t,h) :=
  rat_good.pair_smooth t hh (rat_clear t hh) (A_smooth t hh)

theorem density_cont (hh : h ∈ strip) : Continuous (fun t => density t h) :=
  COne.cont (fun t _ h => density_smooth t h) hh

theorem logTerm_smooth (t : ℝ) (hh : h ∈ strip) : ContDiffAt ℝ 1 (uncurry logTerm) (t,h) := by
  have hp := rat_clear t hh
  have hy : ContDiffAt ℝ 1 (uncurry rat.y) (t,h) := (rat_good.y_smooth t (strip_band hh)).of_le (by norm_num)
  have hd := rat_good.dy_one t (strip_band hh) false
  exact (hd.div (contDiffAt_const.add hy) ((h_pos hh).trans_le hp.1).ne').sub
    (hd.div (contDiffAt_const.sub hy) ((h_pos hh).trans_le hp.2).ne')

theorem logTerm_cont (hh : h ∈ strip) : Continuous (fun t => logTerm t h) :=
  COne.cont (fun t _ h => logTerm_smooth t h) hh

theorem logTerm_eq (hh : h ∈ strip) : (∫ t in (-1:ℝ)..1, logTerm t h) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.log (d+rat.y s h)+Real.log (d-rat.y s h))
      (logTerm t h) t := by
    have hy : HasDerivAt (fun s => rat.y s h) (rat.dy false t h) t := rat_good.dy_has t (strip_band hh) false
    have hp := rat_clear t hh
    apply (((hy.const_add d).log ((h_pos hh).trans_le hp.1).ne').add
      ((hy.const_sub d).log ((h_pos hh).trans_le hp.2).ne')).congr_deriv
    unfold logTerm
    ring
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((logTerm_cont hh).intervalIntegrable (-1) 1)
  rw [hv,rat_y_end,sub_neg_eq_add,←sub_eq_add_neg]
  ring

end
end Full77
