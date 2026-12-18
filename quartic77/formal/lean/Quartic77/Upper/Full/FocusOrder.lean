import Quartic77.Upper.Full.FocusJets

/-! The cofactor has zero homogeneous terms through cubic degree
except for the perturbation, counted as a term of degree three. -/
namespace Whole77.Focus.J
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
def slope0 : ℚ := H.z1*(Data.nu*Data.uW-Data.gamma*H.u)-H.z2*(Data.nu*Data.uU+Data.gamma*H.w)-
  (Data.s0+Data.s1+Data.s2-Data.r0-Data.r1-Data.r2)+Data.uU*H.u+Data.uW*H.w

variable (x y : Jet) (E u w : ℝ)

private theorem projaa : (Jet.add x y).a=x.a+y.a := rfl
private theorem projsa : (Jet.sub x y).a=x.a-y.a := (sub_eq_add_neg _ _).symm
private theorem projna : (Jet.neg x).a= -x.a := rfl
private theorem projma : (Jet.mul x y).a=x.a*y.a := rfl
private theorem projka : (Jet.const u).a=u := rfl
private theorem projla : (Jet.lin u).a=0 := rfl
private theorem projca : (Jet.cub u).a=0 := rfl
private theorem projab : (Jet.add x y).b=x.b+y.b := rfl
private theorem projsb : (Jet.sub x y).b=x.b-y.b := (sub_eq_add_neg _ _).symm
private theorem projnb : (Jet.neg x).b= -x.b := rfl
private theorem projmb : (Jet.mul x y).b=x.a*y.b+x.b*y.a := rfl
private theorem projkb : (Jet.const u).b=0 := rfl
private theorem projlb : (Jet.lin u).b=u := rfl
private theorem projcb : (Jet.cub u).b=0 := rfl
private theorem projac : (Jet.add x y).c=x.c+y.c := rfl
private theorem projsc : (Jet.sub x y).c=x.c-y.c := (sub_eq_add_neg _ _).symm
private theorem projnc : (Jet.neg x).c= -x.c := rfl
private theorem projmc : (Jet.mul x y).c=x.a*y.c+x.b*y.b+x.c*y.a := rfl
private theorem projkc : (Jet.const u).c=0 := rfl
private theorem projlc : (Jet.lin u).c=0 := rfl
private theorem projcc : (Jet.cub u).c=0 := rfl
private theorem projad : (Jet.add x y).d=x.d+y.d := rfl
private theorem projsd : (Jet.sub x y).d=x.d-y.d := (sub_eq_add_neg _ _).symm
private theorem projnd : (Jet.neg x).d= -x.d := rfl
private theorem projmd : (Jet.mul x y).d=x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a := rfl
private theorem projkd : (Jet.const u).d=0 := rfl
private theorem projld : (Jet.lin u).d=0 := rfl
private theorem projcd : (Jet.cub u).d=u := rfl

local macro "jets" : tactic =>
  `(tactic|simp (config := { maxSteps := 100000 }) only [Whole77.Focus.J.xx,
  Whole77.Focus.J.yy,
  Whole77.Focus.J.ll,
  Whole77.Focus.J.zz,
  Whole77.Focus.J.kk,
  Whole77.Focus.J.rs,
  Whole77.Focus.J.sg,
  Whole77.Focus.J.S,
  Whole77.Focus.J.D,
  Whole77.Focus.J.zu,
  Whole77.Focus.J.zw,
  Whole77.Focus.J.ru,
  Whole77.Focus.J.rw1,
  Whole77.Focus.J.omU,
  Whole77.Focus.J.omW,
  Whole77.Focus.J.T,
  Whole77.Focus.J.b,
  Whole77.Focus.J.hu,
  Whole77.Focus.J.hw,
  Whole77.Focus.J.RU,
  Whole77.Focus.J.RW,
  Whole77.Focus.J.NU,
  Whole77.Focus.J.P,
  Whole77.Focus.J.B,
  Whole77.Focus.J.yyU,
  Whole77.Focus.J.llU,
  Whole77.Focus.J.kkU,
  Whole77.Focus.J.rsU,
  Whole77.Focus.J.zuU,
  Whole77.Focus.J.zzU,
  Whole77.Focus.J.ruU,
  Whole77.Focus.J.omUU,
  Whole77.Focus.J.xxU,
  Whole77.Focus.J.bU,
  Whole77.Focus.J.huU,
  Whole77.Focus.J.RUU,
  Whole77.Focus.J.SU,
  Whole77.Focus.J.TU,
  Whole77.Focus.J.NUU,
  Whole77.Focus.J.PW,
  Whole77.Focus.J.kkW,
  Whole77.Focus.J.rsW,
  Whole77.Focus.J.zzW,
  Whole77.Focus.J.omUW,
  Whole77.Focus.J.xxW,
  Whole77.Focus.J.bW,
  Whole77.Focus.J.huW,
  Whole77.Focus.J.SW,
  Whole77.Focus.J.TW,
  Whole77.Focus.J.PU,
  Whole77.Focus.J.omWU,
  Whole77.Focus.J.hwU,
  Whole77.Focus.J.H0,
  Whole77.Focus.J.H1,
  Whole77.Focus.J.C,
  Whole77.Focus.J.speed,Jet.sq,
  projaa,projsa,projna,projma,projka,projla,projca,projab,projsb,projnb,projmb,projkb,projlb,projcb,projac,projsc,projnc,projmc,projkc,projlc,projcc,projad,projsd,projnd,projmd,projkd,projld,projcd,mul_zero,zero_mul,zero_add,add_zero,neg_zero,zero_sub,sub_zero,mul_one,one_mul])

private theorem eqb1 : (2*H.fu*H.z2-H.h1 : ℚ) = 0 := by decide +kernel
private theorem eqb2 : (-2*H.fw*H.z1-H.h2 : ℚ) = 0 := by decide +kernel
private theorem eqc1 : (Data.nu*H.z0+Data.g : ℚ) = 0 := by decide +kernel
private theorem eqd1 : (2*H.fu*H.z4-2*H.pp*H.z2-H.h3 : ℚ) = 0 := by decide +kernel
private theorem eqd2 : (-6*H.fw*H.z3+2*H.qp*H.z1+4*H.fu*H.z5-H.h4 : ℚ) = 0 := by decide +kernel
private theorem eqd3 : (6*H.fu*H.z6-2*H.pq*H.z2-4*H.fw*H.z4-H.h5 : ℚ) = 0 := by decide +kernel
private theorem eqd4 : (-2*H.fw*H.z5+2*H.qq*H.z1-H.h6 : ℚ) = 0 := by decide +kernel

theorem ll_start : (ll E u w).a = (Data.d:ℝ) := by jets
theorem D_start : (D E u w).a = (Data.d:ℝ) := by jets
theorem speed_start : (speed E u w).a = -2*(Data.d:ℝ)^2*(H.fu:ℝ) := by
  jets
  simp only [H.fu,Rat.cast_add,Rat.cast_mul,Rat.cast_one]
  ring
private theorem lowa : (H0 E u w).a = 0 := by jets

private theorem lowb : (H0 E u w).b = 0 := by
  have ht : (H0 E u w).b =
      ((2*H.fu*H.z2-H.h1:ℚ):ℝ)*(u)+
      ((-2*H.fw*H.z1-H.h2:ℚ):ℝ)*(w) := by
    jets
    simp only [slope0,H.u,H.w,H.fu,H.fw,H.lu,H.lw,H.vu,H.vw,H.h1,H.h2,H.h3,H.h4,H.h5,H.h6,H.pp,H.pq,H.qp,H.qq,H.foc,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
    ring
  simpa only [eqb1,eqb2,Rat.cast_zero,zero_mul,zero_add] using ht

private theorem lowc : (H0 E u w).c = 0 := by
  have ht : (H0 E u w).c =
      ((Data.nu*H.z0+Data.g:ℚ):ℝ)*(-4*u*w*((Data.q:ℝ)-(Data.p:ℝ))) := by
    jets
    simp only [slope0,H.u,H.w,H.fu,H.fw,H.lu,H.lw,H.vu,H.vw,H.h1,H.h2,H.h3,H.h4,H.h5,H.h6,H.pp,H.pq,H.qp,H.qq,H.foc,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
    ring
  simpa only [eqc1,Rat.cast_zero,zero_mul,zero_add] using ht

private theorem lowd : (H0 E u w).d = E*(slope0:ℝ) := by
  have ht : (H0 E u w).d =
      ((2*H.fu*H.z4-2*H.pp*H.z2-H.h3:ℚ):ℝ)*(u^3)+
      ((-6*H.fw*H.z3+2*H.qp*H.z1+4*H.fu*H.z5-H.h4:ℚ):ℝ)*(u^2*w)+
      ((6*H.fu*H.z6-2*H.pq*H.z2-4*H.fw*H.z4-H.h5:ℚ):ℝ)*(u*w^2)+
      ((-2*H.fw*H.z5+2*H.qq*H.z1-H.h6:ℚ):ℝ)*(w^3)+E*(slope0:ℝ) := by
    jets
    simp only [slope0,H.u,H.w,H.fu,H.fw,H.lu,H.lw,H.vu,H.vw,H.h1,H.h2,H.h3,H.h4,H.h5,H.h6,H.pp,H.pq,H.qp,H.qq,H.foc,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
    ring
  simpa only [eqd1,eqd2,eqd3,eqd4,Rat.cast_zero,zero_mul,zero_add] using ht

private theorem higha : (H1 E u w).a = (H.z1:ℝ)*(Data.c:ℝ)+(H.z2:ℝ)*(Data.e:ℝ)-(Data.t1:ℝ) := by
  jets
  have he : (Data.c:ℝ)^2+(Data.e:ℝ)^2=1 := rot
  linear_combination -(Data.t1:ℝ)*he

theorem C_law : (C E u w).eval = (E*tau^3)*(H.foc:ℝ)+(C E u w).e*tau^4 := by
  unfold Jet.eval
  simp only [C,projaa,projab,projac,projad,projma,projmb,projmc,projmd,projca,projcb,projcc,projcd,
    lowa,lowb,lowc,lowd,higha,ll_start,mul_zero,zero_mul,add_zero,zero_add]
  have hr : H.foc = Data.d*slope0+H.z1*Data.c+H.z2*Data.e-Data.t1 := rfl
  rw [hr]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul]
  ring

end
end Whole77.Focus.J
