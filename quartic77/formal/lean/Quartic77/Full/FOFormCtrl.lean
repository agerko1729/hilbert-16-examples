import Quartic77.Full.FODriveCtrl
import Quartic77.Full.FOGaugeCtrl
import Quartic77.Full.FOScalar

/-! # Full-oval approximation after subtraction of the periodic primitive -/
namespace Full77
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

theorem sec_pos (t : ℝ) (hh : h ∈ strip) :
    0 < 1+eps*move true true t h-sigma*(ang.mu true t h-gauge t h) := by
  have he : |eps| ≤ eps := (abs_of_pos eps_pos).le
  have hs : |sigma| ≤ eps := (abs_of_pos sigma_pos).le.trans sigma_le
  have ha := Ctrl.small_product he (((move_ctrl true).toG (by decide)).size true t h hh)
  have hb := Ctrl.small_product hs (((mu_ctrl true).toG (by decide)).size true t h hh)
  have hc := Ctrl.small_product hs (gauge_ctrl.size true t h hh)
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,(abs_le.mp hc).1]

theorem F_ctrl : Ctrl F (G^2) := by
  have hg : Ctrl (fun _ => gauge) (10^50000) := gauge_ctrl
  have he := (Coeff.eps_ctrl.pack 0 (by norm_num)).pmul (extra_ctrl true)
  have hf := (extra_ctrl false).padd ((hg.padd he).pmul D_ctrl)
  rw [G,← pow_mul]
  exact hf.pmono (by decide)

theorem F_bounds : Scalar.Bounds F := F_ctrl.bounds (G_mono (by decide))

theorem disp_smooth (hh : h ∈ Scalar.launch) : ContDiffAt ℝ 1 (Scalar.disp D F) h :=
  Scalar.disp_smooth D_bounds F_bounds hh

theorem value_error (hh : h ∈ Scalar.launch) :
    |Scalar.disp D F h - Scalar.nominal F h| < 1/G^40 :=
  Scalar.value_error D_bounds F_bounds hh

theorem slope_error (hh : h ∈ Scalar.launch) :
    |deriv (Scalar.disp D F) h - deriv (Scalar.nominal F) h| < 1/G^40 :=
  Scalar.slope_error D_bounds F_bounds hh

end
end Full77
