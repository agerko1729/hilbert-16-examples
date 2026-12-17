import Quartic77.Upper.Full.WideForm

/-! # Supporting hyperplane at the tangency and clearance of the wall -/
namespace Whole77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192


theorem Rays.Regular.clear {r : Rays} (G : r.Regular) (t : ℝ) {h : ℝ} (hh : h ∈ strip) :
    h ≤ Aux.L (r.y t h) := by
  have hb := strip_band hh
  apply Full77.Clearance.bound (r.x t h) (r.y t h) _ _ hh.1
  · simp only [Chart.Q,Chart.K,r.Uid,r.Wid]
    exact G.height t hb
  · simp only [Chart.Q,r.Uid,r.Wid]
    exact G.Q_pos t hb
  · simp only [Chart.K,r.Uid,r.Wid]
    exact G.K_pos t hb


end
end Whole77

/-! # The half-turn primitive of an antiperiodic differential -/
namespace Whole77
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

private def tube := {v : ℝ×ℝ | v.2 ∈ strip}
private theorem tube_open : IsOpen tube := isOpen_Ioo.preimage continuous_snd

variable {f : ℝ → ℝ → ℝ} {h : ℝ}

def COne (f : ℝ → ℝ → ℝ) := ∀ t h, h ∈ strip → ContDiffAt ℝ 1 (uncurry f) (t,h)

theorem COne.cont (hf : COne f) (hh : h ∈ strip) : Continuous (fun t => f t h) :=
  continuous_iff_continuousAt.mpr (fun t => (d1_has (hf t h hh).differentiableAt_one).continuousAt)

theorem COne.vert (hf : COne f) (t : ℝ) (hh : h ∈ strip) : ContinuousAt (uncurry (d2 f)) (t,h) := by
  have hv : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (0,1)) (t,h) :=
    ((hf t h hh).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hv.congr_of_eventuallyEq
  filter_upwards [tube_open.mem_nhds (show (t,h) ∈ tube from hh)] with p hp
  exact d2_eq (hf _ _ hp).differentiableAt_one

private theorem prim_hor (hf : Continuous (fun s => f s h)) (t : ℝ) :
    HasDerivAt (fun s => prim f s h) ((f t h-f (t+Real.pi) h)/2) t := by
  let g := fun t => ∫ s in (0:ℝ)..t, f s h
  have hg (s : ℝ) : HasDerivAt g (f s h) s := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : (fun s => prim f s h) = fun s => (g s-g (s+Real.pi))/2 := by
    funext s
    dsimp only [prim,g]
    rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s)
      (hf.intervalIntegrable s (s+Real.pi))]
    ring
  rw [he]
  simpa only [mul_one] using
    ((hg t).sub ((hg (t+Real.pi)).comp t ((hasDerivAt_id' t).add_const Real.pi))).div_const 2

theorem prim_der (hf : COne f) (t : ℝ) (hh : h ∈ strip) (ha : f (t+Real.pi) h = -f t h) :
    HasDerivAt (fun s => prim f s h) (f t h) t := by
  apply (prim_hor (hf.cont hh) t).congr_deriv
  rw [ha]
  ring

private theorem prim_vert (hf : COne f) (t : ℝ) (hh : h ∈ strip) :
    HasDerivAt (prim f t) (prim (d2 f) t h) h := by
  have he : ∀ᶠ z in 𝓝 h, Quartic77.Leibniz.Regular (fun _ => t) (fun _ => t+Real.pi)
      (fun z s => f s z) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with z hz
    refine ⟨contDiffAt_const,contDiffAt_const,le_add_of_nonneg_right Real.pi_pos.le,fun s _ => ?_⟩
    exact (hf s z hz).comp (f:=fun p : ℝ×ℝ => (p.2,p.1)) (z,s) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := (Quartic77.Leibniz.hasDerivAt he).neg.div_const 2
  simp only [deriv_const,zero_mul,sub_zero,zero_add] at hd
  exact hd

theorem prim_d2 (hf : COne f) (t : ℝ) (hh : h ∈ strip) :
    d2 (prim f) t h = prim (d2 f) t h := (prim_vert hf t hh).deriv

private theorem prim_cont (hf : ∀ t h, h ∈ strip → ContinuousAt (uncurry f) (t,h)) :
    ContinuousOn (uncurry (prim f)) tube := by
  rw [continuousOn_iff_continuous_restrict]
  let g := fun (v : tube) (s : ℝ) => f (s+v.val.1) v.val.2
  have hc : Continuous (uncurry g) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨v,s⟩
    have hm : Continuous (fun p : tube × ℝ => (p.2+p.1.val.1,p.1.val.2)) := by fun_prop
    exact (hf (s+v.val.1) v.val.2 v.property).comp_of_eq hm.continuousAt rfl
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc 0 Real.pi
  apply (hi.neg.div_const 2).congr
  intro v
  change -(∫ s in (0:ℝ)..Real.pi, f (s+v.val.1) v.val.2)/2 = prim f v.val.1 v.val.2
  rw [intervalIntegral.integral_comp_add_right (fun s => f s v.val.2),zero_add,add_comm Real.pi]
  rfl

theorem prim_smooth (hf : COne f) (t : ℝ) (hh : h ∈ strip) :
    ContDiffAt ℝ 1 (uncurry (prim f)) (t,h) := by
  let c := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  let a := fun s x => c ((f s x-f (s+Real.pi) x)/2)
  let b := fun s x => c (prim (d2 f) s x)
  have ca (v : ℝ×ℝ) (hv : v ∈ tube) : ContinuousAt (uncurry a) v := by
    have hm : Continuous (fun p : ℝ×ℝ => (p.1+Real.pi,p.2)) := by fun_prop
    have hs := ((hf (v.1+Real.pi) v.2 hv).continuousAt.comp_of_eq hm.continuousAt rfl)
    exact c.continuous.continuousAt.comp (((hf _ _ hv).continuousAt.sub hs).div_const _)
  have cb (v : ℝ×ℝ) (hv : v ∈ tube) : ContinuousAt (uncurry b) v :=
    c.continuous.continuousAt.comp ((prim_cont (fun s _ h => hf.vert s h)).continuousAt (tube_open.mem_nhds hv))
  rw [contDiffAt_one_iff]
  refine ⟨fun v => (uncurry a v).coprod (uncurry b v),tube,tube_open.mem_nhds hh,
    fun v hv => ((ca v hv).continuousLinearMapCoprod (cb v hv)).continuousWithinAt,?_⟩
  intro v hv
  apply HasStrictFDerivAt.hasFDerivAt
  refine hasStrictFDerivAt_uncurry_coprod (f:=prim f) (u:=v) (f₁:=a) (f₂:=b) ?_ ?_ (ca v hv) (cb v hv)
  · filter_upwards [tube_open.mem_nhds hv] with w hw
    exact (prim_hor (hf.cont hw) _).hasFDerivAt
  · filter_upwards [tube_open.mem_nhds hv] with w hw
    exact (prim_vert hf _ hw).hasFDerivAt

end
end Whole77

/-! # Regular coefficients of the angular and rational charts -/
namespace Whole77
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
end Whole77

/-! # Reflection after half a turn -/
namespace Whole77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
local notation "π" => Real.pi

private theorem Qneg (u w : ℝ) : Aux.Q (-u) (-w) = Aux.Q u w := by unfold Aux.Q; ring
private theorem Kneg (u w : ℝ) : Aux.K (-u) (-w) = Aux.K u w := by unfold Aux.K; ring
private theorem ou_neg (u w : ℝ) : ou (-u) (-w) = ou u w := by simp only [ou,Qneg]; ring
private theorem ow_neg (u w : ℝ) : ow (-u) (-w) = ow u w := by simp only [ow,Qneg]; ring
private theorem curl_neg (u w : ℝ) : curl (-u) (-w) = -curl u w := by
  simp only [curl,Qneg,Kneg,ou_neg,ow_neg]
  ring

namespace Half
variable (t h : ℝ)
theorem u : ang.U (t+π) h = -ang.U t h := U_half t h
theorem w : ang.W (t+π) h = -ang.W t h := W_half t h
theorem x : ang.x (t+π) h = -ang.x t h := by simp only [Rays.x,u,w]; ring
theorem y : ang.y (t+π) h = -ang.y t h := by simp only [Rays.y,u,w]; ring
theorem Q : ang.Q (t+π) h = ang.Q t h := by simp only [Rays.Q,u,w,Qneg]
theorem K : ang.K (t+π) h = ang.K t h := by simp only [Rays.K,u,w,Kneg]
theorem ab : ang.ab (t+π) h = ang.ab t h := by simp only [Rays.ab,Q,K]
theorem ev : ang.ev (t+π) h = ang.ev t h := by simp only [Rays.ev,Q]
theorem shift : ang.shift (t+π) h = -ang.shift t h := by simp only [Rays.shift,K,u,w,Aux.shift]; ring

variable {h} (hh : h ∈ strip)
include hh
theorem du (i : Bool) : ang.du i (t+π) h = -ang.du i t h := by
  cases i
  · exact U_half_1 t (strip_band hh)
  · exact U_half_2 t (strip_band hh)

theorem dw (i : Bool) : ang.dw i (t+π) h = -ang.dw i t h := by
  cases i
  · exact W_half_1 t (strip_band hh)
  · exact W_half_2 t (strip_band hh)

theorem dx (i : Bool) : ang.dx i (t+π) h = -ang.dx i t h := by
  simp only [Rays.dx,du t hh,dw t hh]; ring
theorem dy (i : Bool) : ang.dy i (t+π) h = -ang.dy i t h := by
  simp only [Rays.dy,du t hh,dw t hh]; ring
theorem dk (i : Bool) : ang.dk i (t+π) h = ang.dk i t h := by
  simp only [Rays.dk,u,w,du t hh,dw t hh,Aux.dK]; ring
theorem ds (i : Bool) : ang.ds i (t+π) h = -ang.ds i t h := by
  simp only [Rays.ds,shift,K,dk t hh,du t hh,dw t hh,Aux.shift]; ring
theorem n (i : Bool) : ang.n i (t+π) h = -ang.n i t h := by
  simp only [Rays.n,ab,u,w,ou_neg,ow_neg,du t hh,dw t hh]; ring
theorem corr (i : Bool) : ang.corr i (t+π) h = ang.corr i t h := by
  simp only [Rays.corr,Aux.correction,ab,u,w,Qneg,Kneg,du t hh,dw t hh]; ring
theorem cur : ang.cur (t+π) h = -ang.cur t h := by
  rw [ang_good.cur_eq (t+π) (strip_band hh),ang_good.cur_eq t (strip_band hh)]
  simp only [du t hh,dw t hh,ab,u,w,curl_neg]; ring
theorem odd : Whole77.odd (t+π) h = -Whole77.odd t h := prim_half (fun s => cur s hh) t
end Half

theorem odd_der (t : ℝ) {h : ℝ} (hh : h ∈ strip) :
    HasDerivAt (fun s => odd s h) (ang.cur t h) t := prim_der cur_one t hh (Half.cur t hh)

end
end Whole77

/-! # Angular and transverse coefficients of the physical one-form -/
namespace Whole77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
local notation "m" => Chart.m

theorem coord_dir (r : Rays) (i : Bool) (t h : ℝ) :
    Aux.U (r.dx i t h) (r.dy i t h) = r.du i t h ∧
    Aux.W (r.dx i t h) (r.dy i t h) = r.dw i t h := by
  unfold Rays.dx Rays.dy Aux.U Aux.W
  change c*(_+_)-e*(_+_)=_ ∧ e*(_+_)+c*(_+_)=_
  constructor
  · linear_combination r.du i t h*rot
  · linear_combination r.dw i t h*rot

theorem omega_eq (u w i j : ℝ) :
    Aux.omega u w i j = ou u w*i+ow u w*j-(Data.g:ℝ)*Aux.dK u w i j := by
  unfold Aux.omega ou ow Aux.dQ
  ring

private theorem norm_id (z k a b u v l T n s j E g M : ℝ)
    (hz : z ≠ 0) (hk : k ≠ 0) (hm : M ≠ 0) (hf : 1+E*(u/k) ≠ 0) :
    (k+E*u)*a+1/M*z*(b+E*v)+E*z*(k+E*u)*l-E*g*(n+E*s+E*j+E*T*l) =
    (z*k)*(1+E*(u/k))*(a/z+b/k/M-E*
      (g*(n/(z*k)+E*((s/(z*k)+(j+T*l)/(z*k)-u/k*(n/(z*k)))/(1+E*(u/k))))-
        (l+((v-u/k*b)/k)/(M*(1+E*(u/k)))))) := by
  have he : k+E*u ≠ 0 := by
    rw [show k+E*u = k*(1+E*(u/k)) by field_simp]
    exact mul_ne_zero hk hf
  field_simp
  ring

theorem alpha_coeff (i : Bool) (t : ℝ) {h : ℝ} (hh : h ∈ strip) (hf : factor true t h ≠ 0) :
    Aux.alpha (x t h) (y t h) (ang.dx i t h) (ang.dy i t h) =
      ang.ab t h*factor true t h*(tag i-eps*drive i true t h) := by
  have hq := (ang_good.Q_pos t (strip_band hh)).ne'
  have hk := (ang_good.K_pos t (strip_band hh)).ne'
  have hm : ang.mu i t h = Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h)/ang.ab t h := by
    rw [omega_eq,sub_div]
    rfl
  have hn : (Data.nu:ℝ) = 1/m := by simp only [Data.nu,Rat.cast_div,Rat.cast_one,Chart.m]
  rw [←ang_good.height_dir t (strip_band hh) i]
  simp only [drive,extra,move,hm,Aux.alpha,hn]
  rw [show Aux.U (x t h) (y t h) = U t h from ang.Uid t h,
    show Aux.W (x t h) (y t h) = W t h from ang.Wid t h,(coord_dir ang i t h).1,(coord_dir ang i t h).2]
  have he := norm_id (Q t h) (K t h) (ang.dq i t h) (ang.dk i t h) (Aux.shift (U t h) (W t h))
    (Aux.shift (ang.du i t h) (ang.dw i t h)) (ang.ell i t h) (Aux.T (x t h))
    (Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.correction (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.b (x t h)*ang.dx i t h) eps gamma m hq hk Chart.m_pos.ne' hf
  rw [show (Data.eps:ℝ)*Aux.b (x t h)*ang.dx i t h=eps*(Aux.b (x t h)*ang.dx i t h)
      from mul_assoc _ _ _]
  exact he

end
end Whole77

/-! # A periodic primitive and the exact return coordinate -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function MeasureTheory
set_option autoImplicit false
local notation "π" => Real.pi
variable (t : ℝ) {h : ℝ} (hh : h ∈ strip)
include hh

private theorem odd_vert :
    d2 (prim (ang.n false)) t h = ang.n true t h-odd t h := by
  have hc : Continuous (fun t => d2 (ang.n false) t h) :=
    continuous_iff_continuousAt.mpr (fun s =>
      ((n_one false).vert s hh).comp (f:=fun u : ℝ => (u,h)) (x:=s) (continuousAt_id.prodMk continuousAt_const))
  have he (s : ℝ) : HasDerivAt (fun u => ang.n true u h)
      (d2 (ang.n false) s h+ang.cur s h) s := by
    apply (d1_has (n_one true s h hh).differentiableAt_one).congr_deriv
    linarith only [ang_good.exterior s (strip_band hh)]
  have h1 := hc.intervalIntegrable (μ:=volume) t (t+π)
  have h2 := (cur_one.cont hh).intervalIntegrable (μ:=volume) t (t+π)
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2,Half.n t hh] at ha
  rw [prim_d2 (n_one false) t hh]
  unfold odd prim
  linarith only [ha]

theorem I_one : ContDiffAt ℝ 1 (uncurry I) (t,h) :=
  (prim_smooth (n_one false) t hh).add (ang_good.ev_one t (strip_band hh))

theorem I_has (i : Bool) : HasDerivAt (row i t h I)
    (ang.mu i t h-gauge t h*tag i) (atV i t h) := by
  have hd : HasDerivAt (row i t h (prim (ang.n false)))
      (ang.n i t h-odd t h*tag i) (atV i t h) := by
    cases i
    · rw [show tag false = 0 from rfl,mul_zero,sub_zero]
      exact prim_der (n_one false) t hh (Half.n t hh false)
    · rw [show tag true = 1 from rfl,mul_one,←odd_vert t hh]
      exact d2_has (prim_smooth (n_one false) t hh).differentiableAt_one
  apply (hd.add (ang_good.ev_has t (strip_band hh) i)).congr_deriv
  unfold gauge
  ring

theorem E_period : E (t+2*π) h = E t h := by
  have ho := prim_half (fun s => Half.n s hh false)
  rw [show t+2*π = (t+π)+π by ring]
  simp only [E,I,Whole77.y,Half.y,Half.shift,Half.ev,ho,neg_neg]

theorem E_one (hf : factor true t h ≠ 0) : ContDiffAt ℝ 1 (uncurry E) (t,h) := by
  have hL : Aux.L (y t h) ≠ 0 := (lt_of_lt_of_le hh.1
    (ang_good.clear t hh)).ne'
  have ha : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => 1+eps*ang.shift p.1 p.2) (t,h) :=
    contDiffAt_const.add (contDiffAt_const.mul (ang_good.shift_one t (strip_band hh)))
  have hb : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => Aux.L (y p.1 p.2)) (t,h) :=
    ((ang_good.y_smooth t (strip_band hh)).of_le (by norm_num)).add contDiffAt_const
  exact ((contDiffAt_snd.add ((ha.log hf).div_const _)).add (contDiffAt_const.mul (hb.log hL))).sub
    (contDiffAt_const.mul (I_one t hh))

theorem E_part (hf : factor true t h ≠ 0) (i : Bool) :
    part i E t h = tag i+eps*move i true t h-sigma*(ang.mu i t h-gauge t h*tag i) := by
  have hb := strip_band hh
  have ht : HasDerivAt (fun s => (cut i t h s).2) (tag i) (atV i t h) := by
    cases i
    · exact hasDerivAt_const t h
    · exact hasDerivAt_id' h
  have ha := (((ang_good.shift_has t hb i).const_mul eps).const_add 1).log
    (by rw [row_self]; exact hf)
  have hc := ((ang_good.dy_has t hb i).add_const d).log
    (by rw [row_self]; exact (lt_of_lt_of_le hh.1 (ang_good.clear t hh)).ne')
  apply via_row i
  apply (((ht.add (ha.div_const Chart.m)).add (hc.const_mul eps)).sub
    ((I_has t hh i).const_mul sigma)).congr_deriv
  simp only [row_self,move,factor,step,if_true,Rays.ell,Aux.L,d,div_eq_mul_inv,mul_inv_rev]
  ring

end
end Whole77
