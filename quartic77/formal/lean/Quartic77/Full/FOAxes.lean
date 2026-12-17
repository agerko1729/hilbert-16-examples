import Quartic77.Full.FOExterior
import Quartic77.Full.FOPrim

/-! # Regular coefficients of the angular and rational charts -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false

def logTerm (t h : ℝ) := rat.dy false t h/(d+rat.y t h)-rat.dy false t h/(d-rat.y t h)

namespace Rays.Regular
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem ev_has (i : Bool) :
    HasDerivAt (row i t h r.ev) (r.mu i t h-r.n i t h-r.ev t h*tag i) (atV i t h) := by
  apply ((hasDerivAt_const (atV i t h) (-(Data.g:ℝ)*Chart.m)).div (G.dq_has t hh i)
    (by rw [row_self]; exact (G.Q_pos t hh).ne')).congr_deriv
  simp only [row_self,mu,ev,ab,←G.height_dir t hh i]
  field_simp [(G.Q_pos t hh).ne',(G.K_pos t hh).ne',Chart.m_pos.ne']
  ring

theorem shift_has (i : Bool) :
    HasDerivAt (row i t h r.shift) (r.ds i t h) (atV i t h) := by
  have hv := ((G.du_has t hh i).const_mul (Data.uU:ℝ)).add ((G.dw_has t hh i).const_mul (Data.uW:ℝ))
  apply (hv.div (G.dk_has t hh i) (by rw [row_self]; exact (G.K_pos t hh).ne')).congr_deriv
  simp only [Pi.add_apply,row_self,ds,shift,Aux.shift]
  field_simp [(G.K_pos t hh).ne']

theorem Q_one : ContDiffAt ℝ 1 (uncurry r.Q) (t,h) := (G.Q_smooth t hh).of_le (by norm_num)
theorem K_one : ContDiffAt ℝ 1 (uncurry r.K) (t,h) := (G.K_smooth t hh).of_le (by norm_num)
theorem U_one : ContDiffAt ℝ 1 (uncurry r.U) (t,h) := (G.U_smooth t hh).of_le (by norm_num)
theorem W_one : ContDiffAt ℝ 1 (uncurry r.W) (t,h) := (G.W_smooth t hh).of_le (by norm_num)
theorem ab_one : ContDiffAt ℝ 1 (uncurry r.ab) (t,h) := (G.Q_one t hh).mul (G.K_one t hh)
theorem ev_one : ContDiffAt ℝ 1 (uncurry r.ev) (t,h) :=
  contDiffAt_const.div (G.Q_one t hh) (G.Q_pos t hh).ne'
theorem shift_one : ContDiffAt ℝ 1 (uncurry r.shift) (t,h) :=
  ((contDiffAt_const.mul (G.U_one t hh)).add (contDiffAt_const.mul (G.W_one t hh))).div
    (G.K_one t hh) (G.K_pos t hh).ne'
theorem dy_one (i : Bool) : ContDiffAt ℝ 1 (uncurry (r.dy i)) (t,h) :=
  (contDiffAt_const.mul (G.du_smooth t hh i)).add (contDiffAt_const.mul (G.dw_smooth t hh i))

private theorem poly_one {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (uncurry f)) :
    ContDiffAt ℝ 1 (fun v : ℝ×ℝ => f (r.U v.1 v.2) (r.W v.1 v.2)) (t,h) :=
  hf.contDiffAt.comp (t,h) ((G.U_one t hh).prodMk (G.W_one t hh))

theorem n_one (i : Bool) : ContDiffAt ℝ 1 (uncurry (r.n i)) (t,h) := by
  have hu := G.poly_one t hh (show ContDiff ℝ 1 (uncurry ou) by unfold uncurry ou Aux.A2 Aux.Q; fun_prop)
  have hw := G.poly_one t hh (show ContDiff ℝ 1 (uncurry ow) by unfold uncurry ow Aux.A1 Aux.Q; fun_prop)
  exact ((hu.mul (G.du_smooth t hh i)).add (hw.mul (G.dw_smooth t hh i))).div
    (G.ab_one t hh) (G.ab_pos t hh).ne'

theorem corr_one (i : Bool) : ContDiffAt ℝ 1 (uncurry (r.corr i)) (t,h) := by
  have hc (a b c : ℝ) : ContDiffAt ℝ 1 (fun v : ℝ×ℝ => a+b*r.Q v.1 v.2+c*r.K v.1 v.2) (t,h) :=
    (contDiffAt_const.add (contDiffAt_const.mul (G.Q_one t hh))).add (contDiffAt_const.mul (G.K_one t hh))
  exact ((((G.W_one t hh).mul (hc _ _ _)).mul (G.du_smooth t hh i)).add
    (((G.U_one t hh).mul (hc _ _ _)).mul (G.dw_smooth t hh i))).div (G.ab_one t hh) (G.ab_pos t hh).ne'

theorem cur_one : ContDiffAt ℝ 1 (uncurry r.cur) (t,h) := by
  have hc : ContDiff ℝ 1 (uncurry curl) := by
    unfold uncurry curl ou ow Aux.A1 Aux.A2 Aux.Q Aux.K
    fun_prop
  have hd := ((G.du_smooth t hh false).mul (G.dw_smooth t hh true)).sub
    ((G.dw_smooth t hh false).mul (G.du_smooth t hh true))
  apply ((hd.mul (G.poly_one t hh hc)).div ((G.ab_one t hh).pow 2)
    (pow_ne_zero _ (G.ab_pos t hh).ne')).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hh)] with v hv
  exact G.cur_eq v.1 hv

theorem te_one : ContDiffAt ℝ 1 (uncurry r.te) (t,h) :=
  (contDiffAt_const.div (G.ab_one t hh) (G.ab_pos t hh).ne').sub (G.ev_one t hh)
theorem tor_one : ContDiffAt ℝ 1 (uncurry r.tor) (t,h) := by
  have ht : ContDiff ℝ 1 Aux.T := by unfold Aux.T; fun_prop
  have hx : ContDiffAt ℝ 1 (uncurry r.x) (t,h) := (G.x_smooth t hh).of_le (by norm_num)
  exact ((ht.contDiffAt.comp (t,h) hx).sub contDiffAt_const).div (G.ab_one t hh) (G.ab_pos t hh).ne'
end Rays.Regular

theorem n_one (i : Bool) : COne (ang.n i) := fun t _ hh => ang_good.n_one t (strip_band hh) i
theorem cur_one : COne ang.cur := fun t _ hh => ang_good.cur_one t (strip_band hh)
theorem odd_smooth (t : ℝ) {h : ℝ} (hh : h ∈ strip) : ContDiffAt ℝ 1 (uncurry odd) (t,h) :=
  prim_smooth cur_one t hh

end
end Full77
