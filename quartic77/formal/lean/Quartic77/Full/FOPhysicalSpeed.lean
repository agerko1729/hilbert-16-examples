import Quartic77.Full.FOPhysicalEnergy
import Quartic77.Full.FODeriv
import Quartic77.Full.FOForm

/-! # The backward physical orientation of the full central chart -/
namespace Full77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set Function
noncomputable section
set_option autoImplicit false
variable {s h : ℝ}

structure Valid (s h : ℝ) : Prop where
  mem : h ∈ strip
  clear : h ≤ Aux.L (y s h)
  vertical : 0 < form (cart s h) (radial s h)
  kernel : form (cart s h) (tangent s h (eps*D true s h)) = 0

theorem Valid.Lpos (v : Valid s h) : 0 < Aux.L (y s h) :=
  (lt_trans (by norm_num) v.mem.1).trans_le v.clear

theorem Valid.energy (v : Valid s h) : |Chart.energy (location s h)-(Chart.T+h)| ≤ tiny := by
  have hh := strip_band v.mem
  have q : 0 < Chart.Q (x s h) (y s h) := by
    rw [Chart.Q,x,y,ang.Uid,ang.Wid]; exact ang_good.Q_pos s hh
  have k : 7/100 < Chart.K (x s h) (y s h) := by
    rw [Chart.K,x,y,ang.Uid,ang.Wid]; exact (ang_good.QK_bounds s hh).2.2.1
  have hp := chart_accuracy q k (v.mem.1.le.trans v.clear)
  rw [x,y,ang.Uid,ang.Wid,ang_good.height s hh] at hp
  exact hp

theorem Valid.side (v : Valid s h) :
    Chart.T < Chart.energy (location s h) ∧ 0 < Chart.ellipse (location s h) := by
  refine ⟨by linarith only [(abs_le.mp v.energy).1,v.mem.1,tiny_le 51 (by decide)],?_⟩
  change 0 < Chart.K (Aux.toPlane (location s h)).1 (Aux.toPlane (location s h)).2
  rw [location,Aux.to_from (cart s h) v.Lpos.ne']
  change 0 < Chart.K (ang.x s h) (ang.y s h)
  rw [Chart.K,ang.Uid,ang.Wid]
  exact ang_good.K_pos s (strip_band v.mem)

theorem Valid.clearance (v : Valid s h) : 1/10^51 < Chart.L (location s h) := by
  rw [Chart.L,location,Aux.fromPlane,one_div_one_div]
  exact v.mem.1.trans_le v.clear

theorem Valid.speed_neg (v : Valid s h) : speed s h < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_pos v.Lpos) (ang_wedge s (strip_band v.mem))) v.vertical

theorem Valid.speed_cont {u : ℝ → ℝ} (v : Valid s (u s)) (hu : ContinuousAt u s) :
    ContinuousAt (fun t => speed t (u t)) s := by
  have hh := strip_band v.mem
  have hc (f : ℝ → ℝ → ℝ) (hf : ContinuousAt (uncurry f) (s,u s)) :
      ContinuousAt (fun t => f t (u t)) s := hf.comp_of_eq (continuousAt_id.prodMk hu) rfl
  have hx : ContDiffAt ℝ 2 (uncurry x) (s,u s) := (ang_good.x_smooth s hh).of_le (by norm_num)
  have hy : ContDiffAt ℝ 2 (uncurry y) (s,u s) := (ang_good.y_smooth s hh).of_le (by norm_num)
  have hp : ContinuousAt (fun t => cart t (u t)) s :=
    (hc x hx.continuousAt).prodMk (hc y hy.continuousAt)
  have x₁ := hc _ (d1_smooth hx).continuousAt
  have y₁ := hc _ (d1_smooth hy).continuousAt
  have x₂ := hc _ (d2_smooth hx).continuousAt
  have y₂ := hc _ (d2_smooth hy).continuousAt
  have hw := (x₂.mul y₁).sub (y₂.mul x₁)
  have hr : ContinuousAt (fun t => radial t (u t)) s := x₂.prodMk y₂
  have hf := form_cont hp hr v.Lpos.ne'
  have hl : ContinuousAt (fun t => Aux.L (y t (u t))) s := hp.snd.add continuousAt_const
  exact ((hl.pow 2).mul hw).div hf v.vertical.ne'

theorem Valid.trajectory {u : ℝ → ℝ} (v : Valid s (u s))
    (hu : HasDerivAt u (eps*D true s (u s)) s) :
    HasDerivAt (fun t => location t (u t))
      (speed s (u s) • field (location s (u s))) s := by
  have hh := strip_band v.mem
  have hx := along ((ang_good.x_smooth s hh).differentiableAt (by norm_num)) (hasDerivAt_id' s) hu
  have hy := along ((ang_good.y_smooth s hh).differentiableAt (by norm_num)) (hasDerivAt_id' s) hu
  simp only [mul_one] at hx hy
  have hp : HasDerivAt (fun t => cart t (u t)) (tangent s (u s) (eps*D true s (u s))) s := hx.prodMk hy
  have he := physical_deriv hp v.Lpos.ne' v.vertical.ne' v.kernel
  have ht (w : ℝ) : wedge (radial s (u s)) (tangent s (u s) w) =
      d2 x s (u s)*d1 y s (u s) - d2 y s (u s)*d1 x s (u s) := by
    unfold wedge radial tangent
    ring
  rw [ht] at he
  exact he

theorem Valid.regular (v : Valid 0 h) :
    ContDiffAt ℝ 1 param h ∧ deriv param h < 0 ∧ wedge (field (line.mark h)) line.dir ≠ 0 := by
  have hh := strip_band v.mem
  have hs := ang_good.lam_smooth 0 hh
  have hp : ContDiffAt ℝ 1 (ang.lam 0) h :=
    ((hs.of_le (by norm_num)).comp (f:=fun a => (0,a)) h (by fun_prop))
  have hn := v.Lpos.ne'
  have hz := hn
  rw [L0] at hz
  have hd := d2_has (hs.differentiableAt (by norm_num))
  refine ⟨hp.div (contDiffAt_const.sub (contDiffAt_const.mul hp)) hz,?_,?_⟩
  · rw [(param_der hn hd).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (ang_good.lam_2_neg 0 hh) (by linarith only [d_sharp.1])) (sq_pos_of_ne_zero hz)
  · rw [mark_eq hn]
    exact transverse hn hd v.vertical

#print axioms Valid.side
#print axioms Valid.trajectory
#print axioms Valid.regular
end
end Full77.Physical
