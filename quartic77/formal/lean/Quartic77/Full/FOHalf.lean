import Quartic77.Full.FOAxes
import Quartic77.Full.FOPhaseHalf

/-! # Reflection after half a turn -/
namespace Full77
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
theorem odd : Full77.odd (t+π) h = -Full77.odd t h := prim_half (fun s => cur s hh) t
end Half

theorem odd_der (t : ℝ) {h : ℝ} (hh : h ∈ strip) :
    HasDerivAt (fun s => odd s h) (ang.cur t h) t := prim_der cur_one t hh (Half.cur t hh)

end
end Full77
