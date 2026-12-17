import Quartic75.Full.FOLevelCoeff

/-! # Weighted bounds of the four cleared polynomial residuals -/
namespace Full75.Level
open CertReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

structure LabelBound (k : Label) : Prop where
  b : Major k.b 10000
  V : Major k.V (1/10^20)
  ρ : Major k.ρ (1/10^20)
  β : Major k.β 1

structure BoxBound (P : Box) (j : ℝ) : Prop where
  i : |P.i| ≤ 1
  t : |P.t j| ≤ 1
  lam : Major (P.lam j) 2
  ld : Major (d1 P.lam j) 5
  lw : Major (d2 P.lam j) 1
  A : Major (P.A j) 1000000
  Ad : Major (d1 P.A j) 1000000
  Fd : Major (d1 P.F j) 1000000

namespace BoxBound
variable {P : Box} {j : ℝ} {k : Label} (h : BoxBound P j)
include h

private def ray : Weight := Weight.const 1 (x:=P.t j) (by simpa only [Rat.cast_one] using h.t)
private def width : Weight := Weight.const 1 (x:=P.i) (by simpa only [Rat.cast_one] using h.i)
private def radius : Weight := Weight.make 2 (f:=P.lam j) (by simpa only [Rat.cast_ofNat] using h.lam)
private def slope : Weight := Weight.make 5 (f:=d1 P.lam j) (by simpa only [Rat.cast_ofNat] using h.ld)
private def speed : Weight := Weight.make 1 (f:=d2 P.lam j) (by simpa only [Rat.cast_one] using h.lw)
private def amp : Weight := Weight.make 1000000 (f:=P.A j) (by simpa only [Rat.cast_ofNat] using h.A)
private def adot : Weight := Weight.make 1000000 (f:=d1 P.A j) (by simpa only [Rat.cast_ofNat] using h.Ad)
private def fdot : Weight := Weight.make 1000000 (f:=d1 P.F j) (by simpa only [Rat.cast_ofNat] using h.Fd)

omit h in
private theorem add_cost (f g : Weight) : (f+g).cost = f.cost+g.cost := rfl
omit h in
private theorem sub_cost (f g : Weight) : (f-g).cost = f.cost+g.cost := rfl
omit h in
private theorem mul_cost (f g : Weight) : (f*g).cost = f.cost*g.cost := rfl
omit h in
private theorem cost0 : (0:Weight).cost = 0 := rfl
omit h in
private theorem cost1 : (1:Weight).cost = 1 := rfl
omit h in
private theorem cost2 : (2:Weight).cost = 2 := rfl
omit h in
private theorem cost5 : (5:Weight).cost = 5 := rfl

local macro "bound_weight" : tactic =>
  `(tactic| norm_num [CertReal.Coeff.B1,
     CertReal.Coeff.B2, CertReal.Coeff.B1d, CertReal.Coeff.B2d,
     CertReal.Coeff.J,
     CertReal.Coeff.L, CertReal.Coeff.Jd, CertReal.Coeff.Ld,
     CertReal.Coeff.Q,
     CertReal.Coeff.K, CertReal.Coeff.den, CertReal.Coeff.U,
     CertReal.Coeff.W,
     CertReal.Coeff.X, CertReal.Coeff.Y, CertReal.Coeff.Ud,
     CertReal.Coeff.Wd,
     CertReal.Coeff.Yd, CertReal.Coeff.shift, CertReal.Coeff.os,
     CertReal.Coeff.ou,
     CertReal.Coeff.ow, CertReal.Coeff.curl, CertReal.Coeff.n0,
     CertReal.Coeff.omega,
     CertReal.Coeff.todd, CertReal.Coeff.D, CertReal.Coeff.D1,
     CertReal.Coeff.D2,
     CertReal.Coeff.turn, CertReal.Coeff.anchor, CertReal.Coeff.gauge,
     CertReal.Coeff.pole, CertReal.Coeff.common, CertReal.Coeff.score, CertReal.Coeff.sq,
     add_cost, sub_cost, mul_cost, cost0, cost1, cost2, cost5,
     Weight.fields, Weight.const, Weight.rat, Weight.make, Weight.var,
     ray, width, radius, slope, speed, amp, adot, fdot])

theorem turn : Major (P.turn j) (10^50) := by
  let m := Weight.fields.turn h.ray h.width h.radius h.slope
  change Major m.fn _
  apply m.result
  dsimp only [m]
  bound_weight

theorem anchor : Major (P.anchor j) (10^50) := by
  let m := Weight.fields.anchor h.ray h.radius h.speed
  change Major m.fn _
  apply m.result
  dsimp only [m]
  bound_weight

theorem gauge : Major (P.gauge j) (10^50) := by
  let m := Weight.fields.gauge h.ray h.width h.radius h.adot
  change Major m.fn _
  apply m.result
  dsimp only [m]
  bound_weight

theorem score (g : LabelBound k) : Major (P.score k j) (10^50) := by
  let b := Weight.make 10000 (f:=k.b) (by simpa only [Rat.cast_ofNat] using g.b)
  let V := Weight.make (1/10^20) (f:=k.V) (by push_cast; exact g.V)
  let r := Weight.make (1/10^20) (f:=k.ρ) (by push_cast; exact g.ρ)
  let β := Weight.make 1 (f:=k.β) (by simpa only [Rat.cast_one] using g.β)
  let m := Weight.fields.score h.ray h.width h.radius h.slope h.amp h.adot b Weight.var V r β h.fdot
  change Major m.fn _
  apply m.result
  dsimp only [m,b,V,r,β]
  bound_weight

#print axioms score
end BoxBound
end
end Full75.Level
