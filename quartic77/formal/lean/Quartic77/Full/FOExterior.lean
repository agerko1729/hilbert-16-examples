import Quartic77.Full.FOPart
import Quartic77.Full.FODeriv

/-! # Exterior derivative of the odd differential on a full oval -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false

private def os (u w : ℝ) := Aux.Q u w*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)
private def os' (u w i j : ℝ) := Aux.dQ u w i j*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)+
  Aux.Q u w*((Data.a2:ℝ)*j-(Data.a5:ℝ)*i)
private def ou' (u w i j : ℝ) := os' u w i j*u+os u w*i-
  ((Data.a4:ℝ)+2*(Data.a5:ℝ)*Aux.Q u w)*Aux.dQ u w i j
private def ow' (u w i j : ℝ) := os' u w i j*w+os u w*j+
  ((Data.a1:ℝ)+2*(Data.a2:ℝ)*Aux.Q u w)*Aux.dQ u w i j

private def diff (u w i j s t v b : ℝ) :=
  let Z := Aux.Q u w*Aux.K u w
  let Z' := Aux.dQ u w i j*Aux.K u w+Aux.Q u w*Aux.dK u w i j
  ((ou' u w i j*s+ou u w*v+ow' u w i j*t+ow u w*b)*Z -
    (ou u w*s+ow u w*t)*Z')/Z^2

private theorem diff_sub (u w i j s t v b : ℝ) :
    diff u w i j s t v b-diff u w s t i j v b =
    (i*t-j*s)*curl u w/(Aux.Q u w*Aux.K u w)^2 := by
  unfold diff curl ou' ow' os' Aux.dQ Aux.dK p q
  ring

namespace Rays.Regular
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem ab_pos : 0 < r.ab t h := mul_pos (G.Q_pos t hh) (G.K_pos t hh)
theorem du_smooth (j : Bool) : ContDiffAt ℝ 1 (uncurry (r.du j)) (t,h) :=
  part_smooth j ((G.U_smooth t hh).of_le (by norm_num))
theorem dw_smooth (j : Bool) : ContDiffAt ℝ 1 (uncurry (r.dw j)) (t,h) :=
  part_smooth j ((G.W_smooth t hh).of_le (by norm_num))

private theorem diff_eq (i j : Bool) : part i (r.n j) t h =
    diff (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h) (r.du j t h) (r.dw j t h)
      (part i (r.du j) t h) (part i (r.dw j) t h) := by
  have u := G.du_has t hh i
  have w := G.dw_has t hh i
  have z := G.dq_has t hh i
  have k := G.dk_has t hh i
  have a := z.mul ((w.const_mul (Data.a2:ℝ)).sub (u.const_mul (Data.a5:ℝ)))
  have b (k l m : ℝ) := ((z.const_mul l).const_add k).add ((z.pow 2).const_mul m)
  have c := (a.mul u).sub (b Data.a3 Data.a4 Data.a5)
  have d := (a.mul w).add (b Data.a0 Data.a1 Data.a2)
  have h1 := c.mul (part_has i (G.du_smooth t hh j).differentiableAt_one)
  have h2 := d.mul (part_has i (G.dw_smooth t hh j).differentiableAt_one)
  have hd := (h1.add h2).div (z.mul k) (by
    simp only [Pi.mul_apply,row_self]; exact (G.ab_pos t hh).ne')
  apply via_row i
  apply hd.congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,row_self]
  unfold diff ou' ow' os' os ou ow Aux.A1 Aux.A2 dq dk Q K
  ring

theorem jac :
    r.du false t h*r.dw true t h-r.dw false t h*r.du true t h =
      Chart.m*r.det t*r.ab t h/(2*r.den t h) := by
  change d1 r.U t h*d2 r.W t h-d1 r.W t h*d2 r.U t h = _
  rw [G.U_1 t hh,G.U_2 t hh,G.W_1 t hh,G.W_2 t hh,G.lam_2 t hh]
  unfold det ab
  field_simp [(G.lam_pos t hh).ne',(G.den_pos t hh).ne']
  ring

theorem cur_eq : r.cur t h =
    (r.du false t h*r.dw true t h-r.dw false t h*r.du true t h)*curl (r.U t h) (r.W t h)/(r.ab t h)^2 := by
  rw [G.jac t hh,cur]
  field_simp [(G.ab_pos t hh).ne',(G.den_pos t hh).ne']

theorem exterior : d1 (r.n true) t h-d2 (r.n false) t h = r.cur t h := by
  change part false (r.n true) t h-part true (r.n false) t h = _
  have hu : part true (r.du false) t h = part false (r.du true) t h :=
    parts_swap true false ((G.U_smooth t hh).of_le (by norm_num))
  have hw : part true (r.dw false) t h = part false (r.dw true) t h :=
    parts_swap true false ((G.W_smooth t hh).of_le (by norm_num))
  rw [G.diff_eq t hh,G.diff_eq t hh,hu,hw,diff_sub,G.cur_eq t hh]
  rfl

end Rays.Regular
end
end Full77
