import Quartic77.Full.FOProjective
import Quartic77.Model.Leibniz
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # The half-turn primitive of an antiperiodic differential -/
namespace Full77.Upper
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

private def tube := {v : ℝ×ℝ | v.2 ∈ band}
private theorem tube_open : IsOpen tube := isOpen_Ioo.preimage continuous_snd

variable {f : ℝ → ℝ → ℝ} {h : ℝ}

def COne (f : ℝ → ℝ → ℝ) := ∀ t h, h ∈ band → ContDiffAt ℝ 1 (uncurry f) (t,h)

theorem COne.cont (hf : COne f) (hh : h ∈ band) : Continuous (fun t => f t h) :=
  continuous_iff_continuousAt.mpr (fun t => (d1_has (hf t h hh).differentiableAt_one).continuousAt)

theorem COne.vert (hf : COne f) (t : ℝ) (hh : h ∈ band) : ContinuousAt (uncurry (d2 f)) (t,h) := by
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

theorem prim_der (hf : COne f) (t : ℝ) (hh : h ∈ band) (ha : f (t+Real.pi) h = -f t h) :
    HasDerivAt (fun s => prim f s h) (f t h) t := by
  apply (prim_hor (hf.cont hh) t).congr_deriv
  rw [ha]
  ring

private theorem prim_vert (hf : COne f) (t : ℝ) (hh : h ∈ band) :
    HasDerivAt (prim f t) (prim (d2 f) t h) h := by
  have he : ∀ᶠ z in 𝓝 h, Quartic77.Leibniz.Regular (fun _ => t) (fun _ => t+Real.pi)
      (fun z s => f s z) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with z hz
    refine ⟨contDiffAt_const,contDiffAt_const,le_add_of_nonneg_right Real.pi_pos.le,fun s _ => ?_⟩
    exact (hf s z hz).comp (f:=fun p : ℝ×ℝ => (p.2,p.1)) (z,s) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := (Quartic77.Leibniz.hasDerivAt he).neg.div_const 2
  simp only [deriv_const,zero_mul,sub_zero,zero_add] at hd
  exact hd

theorem prim_d2 (hf : COne f) (t : ℝ) (hh : h ∈ band) :
    d2 (prim f) t h = prim (d2 f) t h := (prim_vert hf t hh).deriv

private theorem prim_cont (hf : ∀ t h, h ∈ band → ContinuousAt (uncurry f) (t,h)) :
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

theorem prim_smooth (hf : COne f) (t : ℝ) (hh : h ∈ band) :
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


theorem n_one (i : Bool) : COne (ang.n i) := fun t _ hh => ang_good.n_one t hh i
theorem cur_one : COne ang.cur := fun t _ hh => ang_good.cur_one t hh
theorem odd_smooth (t : ℝ) {h : ℝ} (hh : h ∈ band) : ContDiffAt ℝ 1 (uncurry odd) (t,h) :=
  prim_smooth cur_one t hh

open Quartic77.Fixed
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

variable {h} (hh : h ∈ band)
include hh
theorem du (i : Bool) : ang.du i (t+π) h = -ang.du i t h := by
  cases i
  · exact U_half_1 t hh
  · exact U_half_2 t hh

theorem dw (i : Bool) : ang.dw i (t+π) h = -ang.dw i t h := by
  cases i
  · exact W_half_1 t hh
  · exact W_half_2 t hh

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
  rw [ang_good.cur_eq (t+π) hh,ang_good.cur_eq t hh]
  simp only [du t hh,dw t hh,ab,u,w,curl_neg]; ring
theorem odd : Full77.odd (t+π) h = -Full77.odd t h := prim_half (fun s => cur s hh) t
end Half

theorem odd_der (t : ℝ) {h : ℝ} (hh : h ∈ band) :
    HasDerivAt (fun s => odd s h) (ang.cur t h) t := prim_der cur_one t hh (Half.cur t hh)

variable (t : ℝ) {h : ℝ} (hh : h ∈ band)
include hh

namespace Reparam

omit hh in
theorem u : ang.U (phase t) h = rat.U t h := U_phase t h
omit hh in
theorem w : ang.W (phase t) h = rat.W t h := W_phase t h
omit hh in
theorem ab : ang.ab (phase t) h = rat.ab t h := by simp only [Rays.ab,Rays.Q,Rays.K,u,w]
theorem du : rat.du false t h = ang.du false (phase t) h*deriv phase t := (U_phase_1 t hh).symm
theorem dw : rat.dw false t h = ang.dw false (phase t) h*deriv phase t := (W_phase_1 t hh).symm
theorem dv : rat.du true t h = ang.du true (phase t) h := (U_phase_2 t hh).symm
theorem dx : rat.dw true t h = ang.dw true (phase t) h := (W_phase_2 t hh).symm
theorem cur : ang.cur (phase t) h*deriv phase t = rat.cur t h := by
  rw [ang_good.cur_eq (phase t) hh,rat_good.cur_eq t hh,
    du t hh,dw t hh,dv t hh,dx t hh,ab,u,w]
  ring
theorem pair (v : ℝ) : ang.pair (phase t) h v*deriv phase t = rat.pair t h v := by
  unfold Rays.pair Rays.common
  rw [←cur t hh]
  simp only [Rays.te,Rays.tor,Rays.ev,Rays.n,Rays.corr,Rays.dy,Rays.shift,
    ab,Rays.Q,Rays.K,Rays.x,Rays.y,u,w,du t hh,dw t hh,Aux.correction]
  ring
end Reparam

theorem A_der : HasDerivAt (fun s => A s h) (rat.cur t h) t := by
  rw [←Reparam.cur t hh]
  exact (odd_der (phase t) hh).comp t (phase_der t).differentiableAt.hasDerivAt

theorem A_end : A 1 h = -A (-1) h := by
  rw [A,A,phase_left,phase_right]
  simpa only [zero_add] using Half.odd 0 hh

omit hh in
theorem phase_smooth : ContDiff ℝ 1 phase :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)

theorem A_smooth : ContDiffAt ℝ 1 (uncurry A) (t,h) :=
  (odd_smooth (phase t) hh).comp (f:=fun p : ℝ×ℝ => (phase p.1,p.2)) (t,h)
    (((phase_smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

end
end Full77.Upper
