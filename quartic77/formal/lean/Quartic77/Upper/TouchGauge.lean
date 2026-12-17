import Quartic77.Upper.TouchPrim
import Quartic77.Full.FOHalf

/-! The half-turn primitive and its derivatives at heights on both sides of tangency. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
theorem n_one (i : Bool) : COne (ang.n i) := fun t _ hh => ang_good.n_one t hh i
theorem cur_one : COne ang.cur := fun t _ hh => ang_good.cur_one t hh
theorem odd_smooth (t : ℝ) {h : ℝ} (hh : h ∈ band) : ContDiffAt ℝ 1 (uncurry odd) (t,h) :=
  prim_smooth cur_one t hh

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

private theorem odd_vert :
    d2 (prim (ang.n false)) t h = ang.n true t h-odd t h := by
  have hc : Continuous (fun t => d2 (ang.n false) t h) :=
    continuous_iff_continuousAt.mpr (fun s =>
      ((n_one false).vert s hh).comp (f:=fun u : ℝ => (u,h)) (x:=s) (continuousAt_id.prodMk continuousAt_const))
  have he (s : ℝ) : HasDerivAt (fun u => ang.n true u h)
      (d2 (ang.n false) s h+ang.cur s h) s := by
    apply (d1_has (n_one true s h hh).differentiableAt_one).congr_deriv
    linarith only [ang_good.exterior s hh]
  have h1 := hc.intervalIntegrable (μ:=volume) t (t+π)
  have h2 := (cur_one.cont hh).intervalIntegrable (μ:=volume) t (t+π)
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2,Half.n t hh] at ha
  rw [prim_d2 (n_one false) t hh]
  unfold odd prim
  linarith only [ha]

theorem I_one : ContDiffAt ℝ 1 (uncurry I) (t,h) :=
  (prim_smooth (n_one false) t hh).add (ang_good.ev_one t hh)

theorem I_has (i : Bool) : HasDerivAt (row i t h I)
    (ang.mu i t h-gauge t h*tag i) (atV i t h) := by
  have hd : HasDerivAt (row i t h (prim (ang.n false)))
      (ang.n i t h-odd t h*tag i) (atV i t h) := by
    cases i
    · rw [show tag false = 0 from rfl,mul_zero,sub_zero]
      exact prim_der (n_one false) t hh (Half.n t hh false)
    · rw [show tag true = 1 from rfl,mul_one,←odd_vert t hh]
      exact d2_has (prim_smooth (n_one false) t hh).differentiableAt_one
  apply (hd.add (ang_good.ev_has t hh i)).congr_deriv
  unfold gauge
  ring

end
end Full77.Touch
