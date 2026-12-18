import Quartic77.Upper.Full.FocusForm
import Quartic77.Upper.Full.CofactorJet
import Quartic77.Full.FORealNum

/-! Cubic jets of the cofactor and component equations. -/
namespace Whole77.Focus.J
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8192

def xx (E u w : ℝ) : Jet := (Jet.add (Jet.mul (Jet.const (Data.c:ℝ)) (Jet.lin u)) (Jet.mul (Jet.const (Data.e:ℝ)) (Jet.lin w)))
def yy (E u w : ℝ) : Jet := (Jet.add (Jet.mul (Jet.neg (Jet.const (Data.e:ℝ))) (Jet.lin u)) (Jet.mul (Jet.const (Data.c:ℝ)) (Jet.lin w)))
def ll (E u w : ℝ) : Jet := (Jet.add (yy E u w) (Jet.const (Data.d:ℝ)))
def zz (E u w : ℝ) : Jet := (Jet.sub (Jet.sub (Jet.const 1) (Jet.sq (Jet.lin u))) (Jet.sq (Jet.lin w)))
def kk (E u w : ℝ) : Jet := (Jet.sub (Jet.sub (Jet.const 1) (Jet.mul (Jet.const (Data.p:ℝ)) (Jet.sq (Jet.lin u)))) (Jet.mul (Jet.const (Data.q:ℝ)) (Jet.sq (Jet.lin w))))
def rs (E u w : ℝ) : Jet := (Jet.add (kk E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.mul (Jet.const (Data.uU:ℝ)) (Jet.lin u)) (Jet.mul (Jet.const (Data.uW:ℝ)) (Jet.lin w)))))
def sg (E u w : ℝ) : Jet := (Jet.mul (Jet.cub E) (Jet.const (Data.gamma:ℝ)))
def S (E u w : ℝ) : Jet := (Jet.mul (zz E u w) (rs E u w))
def D (E u w : ℝ) : Jet := (Jet.mul (ll E u w) (S E u w))
def zu (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const 2)) (Jet.lin u))
def zw (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const 2)) (Jet.lin w))
def ru (E u w : ℝ) : Jet := (Jet.add (Jet.mul (Jet.mul (Jet.neg (Jet.const 2)) (Jet.const (Data.p:ℝ))) (Jet.lin u)) (Jet.mul (Jet.cub E) (Jet.const (Data.uU:ℝ))))
def rw1 (E u w : ℝ) : Jet := (Jet.add (Jet.mul (Jet.mul (Jet.neg (Jet.const 2)) (Jet.const (Data.q:ℝ))) (Jet.lin w)) (Jet.mul (Jet.cub E) (Jet.const (Data.uW:ℝ))))
def omU (E u w : ℝ) : Jet := (Jet.add (Jet.sub (Jet.mul (Jet.mul (zz E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u)))) (Jet.lin u)) (Jet.add (Jet.add (Jet.const (Data.a3:ℝ)) (Jet.mul (Jet.const (Data.a4:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.sq (zz E u w))))) (Jet.mul (Jet.mul (Jet.mul (Jet.const 2) (Jet.const (Data.g:ℝ))) (Jet.const (Data.p:ℝ))) (Jet.lin u)))
def omW (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.mul (Jet.mul (zz E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u)))) (Jet.lin w)) (Jet.add (Jet.add (Jet.const (Data.a0:ℝ)) (Jet.mul (Jet.const (Data.a1:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.sq (zz E u w))))) (Jet.mul (Jet.mul (Jet.mul (Jet.const 2) (Jet.const (Data.g:ℝ))) (Jet.const (Data.q:ℝ))) (Jet.lin w)))
def T (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.add (Jet.const (Data.t0:ℝ)) (Jet.mul (Jet.const (Data.t1:ℝ)) (xx E u w))) (Jet.mul (Jet.mul (Jet.const (Data.t3:ℝ)) (Jet.sq (xx E u w))) (xx E u w))) (Jet.mul (Jet.mul (Jet.const (Data.t5:ℝ)) (Jet.sq (Jet.sq (xx E u w)))) (xx E u w)))
def b (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const (Data.t5:ℝ))) (Jet.sq (Jet.sq (xx E u w))))
def hu (E u w : ℝ) : Jet := (Jet.add (omU E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.mul (Jet.lin w) (Jet.add (Jet.add (Jet.const (Data.r0:ℝ)) (Jet.mul (Jet.const (Data.r1:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.r2:ℝ)) (kk E u w)))) (Jet.mul (Jet.const (Data.c:ℝ)) (b E u w)))))
def hw (E u w : ℝ) : Jet := (Jet.add (omW E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.mul (Jet.lin u) (Jet.add (Jet.add (Jet.const (Data.s0:ℝ)) (Jet.mul (Jet.const (Data.s1:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.s2:ℝ)) (kk E u w)))) (Jet.mul (Jet.const (Data.e:ℝ)) (b E u w)))))
def RU (E u w : ℝ) : Jet := (Jet.sub (Jet.add (Jet.mul (rs E u w) (zu E u w)) (Jet.mul (Jet.mul (Jet.const (Data.nu:ℝ)) (zz E u w)) (ru E u w))) (Jet.mul (sg E u w) (hu E u w)))
def RW (E u w : ℝ) : Jet := (Jet.sub (Jet.add (Jet.mul (rs E u w) (zw E u w)) (Jet.mul (Jet.mul (Jet.const (Data.nu:ℝ)) (zz E u w)) (rw1 E u w))) (Jet.mul (sg E u w) (hw E u w)))
def NU (E u w : ℝ) : Jet := (Jet.sub (Jet.mul (ll E u w) (RU E u w)) (Jet.mul (Jet.mul (Jet.cub E) (Jet.sub (S E u w) (Jet.mul (sg E u w) (T E u w)))) (Jet.const (Data.e:ℝ))))
def P (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.add (Jet.add (Jet.add (Jet.add (Jet.mul (Jet.const (H.z1:ℝ)) (Jet.lin u)) (Jet.mul (Jet.const (H.z2:ℝ)) (Jet.lin w))) (Jet.mul (Jet.const (H.z0:ℝ)) (Jet.add (Jet.sq (Jet.lin u)) (Jet.sq (Jet.lin w))))) (Jet.mul (Jet.mul (Jet.const (H.z3:ℝ)) (Jet.sq (Jet.lin u))) (Jet.lin u))) (Jet.mul (Jet.mul (Jet.const (H.z4:ℝ)) (Jet.sq (Jet.lin u))) (Jet.lin w))) (Jet.mul (Jet.mul (Jet.const (H.z5:ℝ)) (Jet.lin u)) (Jet.sq (Jet.lin w)))) (Jet.mul (Jet.mul (Jet.const (H.z6:ℝ)) (Jet.sq (Jet.lin w))) (Jet.lin w)))
def B (E u w : ℝ) : Jet := (Jet.add (Jet.const 1) (Jet.mul (sg E u w) (P E u w)))
def yyU (E u w : ℝ) : Jet := (Jet.neg (Jet.const (Data.e:ℝ)))
def llU (E u w : ℝ) : Jet := (yyU E u w)
def kkU (E u w : ℝ) : Jet := (Jet.neg (Jet.mul (Jet.const (Data.p:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin u))))
def rsU (E u w : ℝ) : Jet := (Jet.add (kkU E u w) (Jet.mul (Jet.cub E) (Jet.const (Data.uU:ℝ))))
def zuU (E u w : ℝ) : Jet := (Jet.neg (Jet.const 2))
def zzU (E u w : ℝ) : Jet := (Jet.neg (Jet.mul (Jet.const 2) (Jet.lin u)))
def ruU (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const 2)) (Jet.const (Data.p:ℝ)))
def omUU (E u w : ℝ) : Jet := (Jet.add (Jet.sub (Jet.add (Jet.mul (Jet.add (Jet.mul (zzU E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u)))) (Jet.mul (zz E u w) (Jet.neg (Jet.const (Data.a5:ℝ))))) (Jet.lin u)) (Jet.mul (zz E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u))))) (Jet.add (Jet.mul (Jet.const (Data.a4:ℝ)) (zzU E u w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (zz E u w)) (zzU E u w))))) (Jet.mul (Jet.mul (Jet.const 2) (Jet.const (Data.g:ℝ))) (Jet.const (Data.p:ℝ))))
def xxU (E u w : ℝ) : Jet := (Jet.const (Data.c:ℝ))
def bU (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const (Data.t5:ℝ))) (Jet.mul (Jet.mul (Jet.const 2) (Jet.sq (xx E u w))) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxU E u w))))
def huU (E u w : ℝ) : Jet := (Jet.add (omUU E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.mul (Jet.lin w) (Jet.add (Jet.mul (Jet.const (Data.r1:ℝ)) (zzU E u w)) (Jet.mul (Jet.const (Data.r2:ℝ)) (kkU E u w)))) (Jet.mul (Jet.const (Data.c:ℝ)) (bU E u w)))))
def RUU (E u w : ℝ) : Jet := (Jet.sub (Jet.add (Jet.add (Jet.mul (rsU E u w) (zu E u w)) (Jet.mul (rs E u w) (zuU E u w))) (Jet.add (Jet.mul (Jet.mul (Jet.const (Data.nu:ℝ)) (zzU E u w)) (ru E u w)) (Jet.mul (Jet.mul (Jet.const (Data.nu:ℝ)) (zz E u w)) (ruU E u w)))) (Jet.mul (sg E u w) (huU E u w)))
def SU (E u w : ℝ) : Jet := (Jet.add (Jet.mul (zzU E u w) (rs E u w)) (Jet.mul (zz E u w) (rsU E u w)))
def TU (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.mul (Jet.const (Data.t1:ℝ)) (xxU E u w)) (Jet.add (Jet.mul (Jet.mul (Jet.const (Data.t3:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxU E u w))) (xx E u w)) (Jet.mul (Jet.mul (Jet.const (Data.t3:ℝ)) (Jet.sq (xx E u w))) (xxU E u w)))) (Jet.add (Jet.mul (Jet.mul (Jet.const (Data.t5:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (Jet.sq (xx E u w))) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxU E u w)))) (xx E u w)) (Jet.mul (Jet.mul (Jet.const (Data.t5:ℝ)) (Jet.sq (Jet.sq (xx E u w)))) (xxU E u w))))
def NUU (E u w : ℝ) : Jet := (Jet.sub (Jet.add (Jet.mul (llU E u w) (RU E u w)) (Jet.mul (ll E u w) (RUU E u w))) (Jet.mul (Jet.mul (Jet.cub E) (Jet.sub (SU E u w) (Jet.mul (sg E u w) (TU E u w)))) (Jet.const (Data.e:ℝ))))
def PW (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.add (Jet.add (Jet.const (H.z2:ℝ)) (Jet.mul (Jet.const (H.z0:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin w)))) (Jet.mul (Jet.const (H.z4:ℝ)) (Jet.sq (Jet.lin u)))) (Jet.mul (Jet.mul (Jet.const (H.z5:ℝ)) (Jet.lin u)) (Jet.mul (Jet.const 2) (Jet.lin w)))) (Jet.add (Jet.mul (Jet.mul (Jet.const (H.z6:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin w))) (Jet.lin w)) (Jet.mul (Jet.const (H.z6:ℝ)) (Jet.sq (Jet.lin w)))))
def kkW (E u w : ℝ) : Jet := (Jet.neg (Jet.mul (Jet.const (Data.q:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin w))))
def rsW (E u w : ℝ) : Jet := (Jet.add (kkW E u w) (Jet.mul (Jet.cub E) (Jet.const (Data.uW:ℝ))))
def zzW (E u w : ℝ) : Jet := (Jet.neg (Jet.mul (Jet.const 2) (Jet.lin w)))
def omUW (E u w : ℝ) : Jet := (Jet.sub (Jet.mul (Jet.add (Jet.mul (zzW E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u)))) (Jet.mul (zz E u w) (Jet.const (Data.a2:ℝ)))) (Jet.lin u)) (Jet.add (Jet.mul (Jet.const (Data.a4:ℝ)) (zzW E u w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (zz E u w)) (zzW E u w)))))
def xxW (E u w : ℝ) : Jet := (Jet.const (Data.e:ℝ))
def bW (E u w : ℝ) : Jet := (Jet.mul (Jet.neg (Jet.const (Data.t5:ℝ))) (Jet.mul (Jet.mul (Jet.const 2) (Jet.sq (xx E u w))) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxW E u w))))
def huW (E u w : ℝ) : Jet := (Jet.add (omUW E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.add (Jet.add (Jet.add (Jet.const (Data.r0:ℝ)) (Jet.mul (Jet.const (Data.r1:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.r2:ℝ)) (kk E u w))) (Jet.mul (Jet.lin w) (Jet.add (Jet.mul (Jet.const (Data.r1:ℝ)) (zzW E u w)) (Jet.mul (Jet.const (Data.r2:ℝ)) (kkW E u w))))) (Jet.mul (Jet.const (Data.c:ℝ)) (bW E u w)))))
def SW (E u w : ℝ) : Jet := (Jet.add (Jet.mul (zzW E u w) (rs E u w)) (Jet.mul (zz E u w) (rsW E u w)))
def TW (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.mul (Jet.const (Data.t1:ℝ)) (xxW E u w)) (Jet.add (Jet.mul (Jet.mul (Jet.const (Data.t3:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxW E u w))) (xx E u w)) (Jet.mul (Jet.mul (Jet.const (Data.t3:ℝ)) (Jet.sq (xx E u w))) (xxW E u w)))) (Jet.add (Jet.mul (Jet.mul (Jet.const (Data.t5:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (Jet.sq (xx E u w))) (Jet.mul (Jet.mul (Jet.const 2) (xx E u w)) (xxW E u w)))) (xx E u w)) (Jet.mul (Jet.mul (Jet.const (Data.t5:ℝ)) (Jet.sq (Jet.sq (xx E u w)))) (xxW E u w))))
def PU (E u w : ℝ) : Jet := (Jet.add (Jet.add (Jet.add (Jet.add (Jet.const (H.z1:ℝ)) (Jet.mul (Jet.const (H.z0:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin u)))) (Jet.add (Jet.mul (Jet.mul (Jet.const (H.z3:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin u))) (Jet.lin u)) (Jet.mul (Jet.const (H.z3:ℝ)) (Jet.sq (Jet.lin u))))) (Jet.mul (Jet.mul (Jet.const (H.z4:ℝ)) (Jet.mul (Jet.const 2) (Jet.lin u))) (Jet.lin w))) (Jet.mul (Jet.const (H.z5:ℝ)) (Jet.sq (Jet.lin w))))
def omWU (E u w : ℝ) : Jet := (Jet.add (Jet.mul (Jet.add (Jet.mul (zzU E u w) (Jet.sub (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.lin w)) (Jet.mul (Jet.const (Data.a5:ℝ)) (Jet.lin u)))) (Jet.mul (zz E u w) (Jet.neg (Jet.const (Data.a5:ℝ))))) (Jet.lin w)) (Jet.add (Jet.mul (Jet.const (Data.a1:ℝ)) (zzU E u w)) (Jet.mul (Jet.const (Data.a2:ℝ)) (Jet.mul (Jet.mul (Jet.const 2) (zz E u w)) (zzU E u w)))))
def hwU (E u w : ℝ) : Jet := (Jet.add (omWU E u w) (Jet.mul (Jet.cub E) (Jet.add (Jet.add (Jet.add (Jet.add (Jet.const (Data.s0:ℝ)) (Jet.mul (Jet.const (Data.s1:ℝ)) (zz E u w))) (Jet.mul (Jet.const (Data.s2:ℝ)) (kk E u w))) (Jet.mul (Jet.lin u) (Jet.add (Jet.mul (Jet.const (Data.s1:ℝ)) (zzU E u w)) (Jet.mul (Jet.const (Data.s2:ℝ)) (kkU E u w))))) (Jet.mul (Jet.const (Data.e:ℝ)) (bU E u w)))))
def H0 (E u w : ℝ) : Jet := (Jet.sub (Jet.mul (S E u w) (Jet.sub (Jet.mul (PU E u w) (RW E u w)) (Jet.mul (PW E u w) (RU E u w)))) (Jet.mul (B E u w) (Jet.add (Jet.sub (Jet.mul (S E u w) (Jet.sub (hwU E u w) (huW E u w))) (Jet.mul (SU E u w) (hw E u w))) (Jet.mul (SW E u w) (hu E u w)))))
def H1 (E u w : ℝ) : Jet := (Jet.sub (Jet.mul (Jet.mul (S E u w) (Jet.sub (S E u w) (Jet.mul (sg E u w) (T E u w)))) (Jet.add (Jet.mul (PU E u w) (Jet.const (Data.c:ℝ))) (Jet.mul (PW E u w) (Jet.const (Data.e:ℝ))))) (Jet.mul (B E u w) (Jet.sub (Jet.mul (S E u w) (Jet.add (Jet.mul (Jet.const (Data.c:ℝ)) (TU E u w)) (Jet.mul (Jet.const (Data.e:ℝ)) (TW E u w)))) (Jet.mul (T E u w) (Jet.add (Jet.mul (Jet.const (Data.c:ℝ)) (SU E u w)) (Jet.mul (Jet.const (Data.e:ℝ)) (SW E u w)))))))
def C (E u w : ℝ) : Jet := (Jet.add (Jet.mul (ll E u w) (H0 E u w)) (Jet.mul (Jet.cub E) (H1 E u w)))
def speed (E u w : ℝ) : Jet := (Jet.sub (Jet.mul (ll E u w) (NUU E u w)) (Jet.mul (Jet.mul (Jet.const 3) (llU E u w)) (NU E u w)))

theorem evalxx (E u w : ℝ) : (xx E u w).eval = Fn.xx (E*tau^3) (u*tau) (w*tau) := by
  simp only [xx,Fn.xx,Jet.ev_add,Jet.ev_mul,Jet.ev_const,Jet.ev_lin]
theorem evalyy (E u w : ℝ) : (yy E u w).eval = Fn.yy (E*tau^3) (u*tau) (w*tau) := by
  simp only [yy,Fn.yy,Jet.ev_add,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_lin]
theorem evalll (E u w : ℝ) : (ll E u w).eval = Fn.ll (E*tau^3) (u*tau) (w*tau) := by
  simp only [ll,Fn.ll,Jet.ev_add,Jet.ev_const,evalyy]
theorem evalzz (E u w : ℝ) : (zz E u w).eval = Fn.zz (E*tau^3) (u*tau) (w*tau) := by
  simp only [zz,Fn.zz,Jet.ev_sub,Jet.ev_const,Jet.ev_sq,Jet.ev_lin]
theorem evalkk (E u w : ℝ) : (kk E u w).eval = Fn.kk (E*tau^3) (u*tau) (w*tau) := by
  simp only [kk,Fn.kk,Jet.ev_sub,Jet.ev_const,Jet.ev_mul,Jet.ev_sq,Jet.ev_lin]
theorem evalrs (E u w : ℝ) : (rs E u w).eval = Fn.rs (E*tau^3) (u*tau) (w*tau) := by
  simp only [rs,Fn.rs,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,Jet.ev_lin,evalkk]
theorem evalsg (E u w : ℝ) : (sg E u w).eval = Fn.sg (E*tau^3) (u*tau) (w*tau) := by
  simp only [sg,Fn.sg,Jet.ev_mul,Jet.ev_cub,Jet.ev_const]
theorem evalS (E u w : ℝ) : (S E u w).eval = Fn.S (E*tau^3) (u*tau) (w*tau) := by
  simp only [S,Fn.S,Jet.ev_mul,evalzz,evalrs]
theorem evalD (E u w : ℝ) : (D E u w).eval = Fn.D (E*tau^3) (u*tau) (w*tau) := by
  simp only [D,Fn.D,Jet.ev_mul,evalll,evalS]
theorem evalzu (E u w : ℝ) : (zu E u w).eval = Fn.zu (E*tau^3) (u*tau) (w*tau) := by
  simp only [zu,Fn.zu,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_lin]
theorem evalzw (E u w : ℝ) : (zw E u w).eval = Fn.zw (E*tau^3) (u*tau) (w*tau) := by
  simp only [zw,Fn.zw,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_lin]
theorem evalru (E u w : ℝ) : (ru E u w).eval = Fn.ru (E*tau^3) (u*tau) (w*tau) := by
  simp only [ru,Fn.ru,Jet.ev_add,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_lin,Jet.ev_cub]
theorem evalrw1 (E u w : ℝ) : (rw1 E u w).eval = Fn.rw1 (E*tau^3) (u*tau) (w*tau) := by
  simp only [rw1,Fn.rw1,Jet.ev_add,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_lin,Jet.ev_cub]
theorem evalomU (E u w : ℝ) : (omU E u w).eval = Fn.omU (E*tau^3) (u*tau) (w*tau) := by
  simp only [omU,Fn.omU,Jet.ev_add,Jet.ev_sub,Jet.ev_mul,Jet.ev_const,Jet.ev_lin,Jet.ev_sq,evalzz]
theorem evalomW (E u w : ℝ) : (omW E u w).eval = Fn.omW (E*tau^3) (u*tau) (w*tau) := by
  simp only [omW,Fn.omW,Jet.ev_add,Jet.ev_mul,Jet.ev_sub,Jet.ev_const,Jet.ev_lin,Jet.ev_sq,evalzz]
theorem evalT (E u w : ℝ) : (T E u w).eval = Fn.T (E*tau^3) (u*tau) (w*tau) := by
  simp only [T,Fn.T,Jet.ev_add,Jet.ev_const,Jet.ev_mul,Jet.ev_sq,evalxx]
theorem evalb (E u w : ℝ) : (b E u w).eval = Fn.b (E*tau^3) (u*tau) (w*tau) := by
  simp only [b,Fn.b,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_sq,evalxx]
theorem evalhu (E u w : ℝ) : (hu E u w).eval = Fn.hu (E*tau^3) (u*tau) (w*tau) := by
  simp only [hu,Fn.hu,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_lin,Jet.ev_const,evalomU,evalzz,evalkk,evalb]
theorem evalhw (E u w : ℝ) : (hw E u w).eval = Fn.hw (E*tau^3) (u*tau) (w*tau) := by
  simp only [hw,Fn.hw,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_lin,Jet.ev_const,evalomW,evalzz,evalkk,evalb]
theorem evalRU (E u w : ℝ) : (RU E u w).eval = Fn.RU (E*tau^3) (u*tau) (w*tau) := by
  simp only [RU,Fn.RU,Jet.ev_sub,Jet.ev_add,Jet.ev_mul,Jet.ev_const,evalrs,evalzu,evalzz,evalru,evalsg,evalhu]
theorem evalRW (E u w : ℝ) : (RW E u w).eval = Fn.RW (E*tau^3) (u*tau) (w*tau) := by
  simp only [RW,Fn.RW,Jet.ev_sub,Jet.ev_add,Jet.ev_mul,Jet.ev_const,evalrs,evalzw,evalzz,evalrw1,evalsg,evalhw]
theorem evalNU (E u w : ℝ) : (NU E u w).eval = Fn.NU (E*tau^3) (u*tau) (w*tau) := by
  simp only [NU,Fn.NU,Jet.ev_sub,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,evalll,evalRU,evalS,evalsg,evalT]
theorem evalP (E u w : ℝ) : (P E u w).eval = Fn.P (E*tau^3) (u*tau) (w*tau) := by
  simp only [P,Fn.P,Jet.ev_add,Jet.ev_mul,Jet.ev_const,Jet.ev_lin,Jet.ev_sq]
theorem evalB (E u w : ℝ) : (B E u w).eval = Fn.B (E*tau^3) (u*tau) (w*tau) := by
  simp only [B,Fn.B,Jet.ev_add,Jet.ev_const,Jet.ev_mul,evalsg,evalP]
theorem evalyyU (E u w : ℝ) : (yyU E u w).eval = Fn.yyU (E*tau^3) (u*tau) (w*tau) := by
  simp only [yyU,Fn.yyU,Jet.ev_neg,Jet.ev_const]
theorem evalllU (E u w : ℝ) : (llU E u w).eval = Fn.llU (E*tau^3) (u*tau) (w*tau) := by
  simp only [llU,Fn.llU,evalyyU]
theorem evalkkU (E u w : ℝ) : (kkU E u w).eval = Fn.kkU (E*tau^3) (u*tau) (w*tau) := by
  simp only [kkU,Fn.kkU,Jet.ev_neg,Jet.ev_mul,Jet.ev_const,Jet.ev_lin]
theorem evalrsU (E u w : ℝ) : (rsU E u w).eval = Fn.rsU (E*tau^3) (u*tau) (w*tau) := by
  simp only [rsU,Fn.rsU,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,evalkkU]
theorem evalzuU (E u w : ℝ) : (zuU E u w).eval = Fn.zuU (E*tau^3) (u*tau) (w*tau) := by
  simp only [zuU,Fn.zuU,Jet.ev_neg,Jet.ev_const]
theorem evalzzU (E u w : ℝ) : (zzU E u w).eval = Fn.zzU (E*tau^3) (u*tau) (w*tau) := by
  simp only [zzU,Fn.zzU,Jet.ev_neg,Jet.ev_mul,Jet.ev_const,Jet.ev_lin]
theorem evalruU (E u w : ℝ) : (ruU E u w).eval = Fn.ruU (E*tau^3) (u*tau) (w*tau) := by
  simp only [ruU,Fn.ruU,Jet.ev_mul,Jet.ev_neg,Jet.ev_const]
theorem evalomUU (E u w : ℝ) : (omUU E u w).eval = Fn.omUU (E*tau^3) (u*tau) (w*tau) := by
  simp only [omUU,Fn.omUU,Jet.ev_add,Jet.ev_sub,Jet.ev_mul,Jet.ev_const,Jet.ev_lin,Jet.ev_neg,evalzzU,evalzz]
theorem evalxxU (E u w : ℝ) : (xxU E u w).eval = Fn.xxU (E*tau^3) (u*tau) (w*tau) := by
  simp only [xxU,Fn.xxU,Jet.ev_const]
theorem evalbU (E u w : ℝ) : (bU E u w).eval = Fn.bU (E*tau^3) (u*tau) (w*tau) := by
  simp only [bU,Fn.bU,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_sq,evalxx,evalxxU]
theorem evalhuU (E u w : ℝ) : (huU E u w).eval = Fn.huU (E*tau^3) (u*tau) (w*tau) := by
  simp only [huU,Fn.huU,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_lin,Jet.ev_const,evalomUU,evalzzU,evalkkU,evalbU]
theorem evalRUU (E u w : ℝ) : (RUU E u w).eval = Fn.RUU (E*tau^3) (u*tau) (w*tau) := by
  simp only [RUU,Fn.RUU,Jet.ev_sub,Jet.ev_add,Jet.ev_mul,Jet.ev_const,evalrsU,evalzu,evalrs,evalzuU,evalzzU,evalru,evalzz,evalruU,evalsg,evalhuU]
theorem evalSU (E u w : ℝ) : (SU E u w).eval = Fn.SU (E*tau^3) (u*tau) (w*tau) := by
  simp only [SU,Fn.SU,Jet.ev_add,Jet.ev_mul,evalzzU,evalrs,evalzz,evalrsU]
theorem evalTU (E u w : ℝ) : (TU E u w).eval = Fn.TU (E*tau^3) (u*tau) (w*tau) := by
  simp only [TU,Fn.TU,Jet.ev_add,Jet.ev_mul,Jet.ev_const,Jet.ev_sq,evalxxU,evalxx]
theorem evalNUU (E u w : ℝ) : (NUU E u w).eval = Fn.NUU (E*tau^3) (u*tau) (w*tau) := by
  simp only [NUU,Fn.NUU,Jet.ev_sub,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,evalllU,evalRU,evalll,evalRUU,evalSU,evalsg,evalTU]
theorem evalPW (E u w : ℝ) : (PW E u w).eval = Fn.PW (E*tau^3) (u*tau) (w*tau) := by
  simp only [PW,Fn.PW,Jet.ev_add,Jet.ev_const,Jet.ev_mul,Jet.ev_lin,Jet.ev_sq]
theorem evalkkW (E u w : ℝ) : (kkW E u w).eval = Fn.kkW (E*tau^3) (u*tau) (w*tau) := by
  simp only [kkW,Fn.kkW,Jet.ev_neg,Jet.ev_mul,Jet.ev_const,Jet.ev_lin]
theorem evalrsW (E u w : ℝ) : (rsW E u w).eval = Fn.rsW (E*tau^3) (u*tau) (w*tau) := by
  simp only [rsW,Fn.rsW,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,evalkkW]
theorem evalzzW (E u w : ℝ) : (zzW E u w).eval = Fn.zzW (E*tau^3) (u*tau) (w*tau) := by
  simp only [zzW,Fn.zzW,Jet.ev_neg,Jet.ev_mul,Jet.ev_const,Jet.ev_lin]
theorem evalomUW (E u w : ℝ) : (omUW E u w).eval = Fn.omUW (E*tau^3) (u*tau) (w*tau) := by
  simp only [omUW,Fn.omUW,Jet.ev_sub,Jet.ev_mul,Jet.ev_add,Jet.ev_const,Jet.ev_lin,evalzzW,evalzz]
theorem evalxxW (E u w : ℝ) : (xxW E u w).eval = Fn.xxW (E*tau^3) (u*tau) (w*tau) := by
  simp only [xxW,Fn.xxW,Jet.ev_const]
theorem evalbW (E u w : ℝ) : (bW E u w).eval = Fn.bW (E*tau^3) (u*tau) (w*tau) := by
  simp only [bW,Fn.bW,Jet.ev_mul,Jet.ev_neg,Jet.ev_const,Jet.ev_sq,evalxx,evalxxW]
theorem evalhuW (E u w : ℝ) : (huW E u w).eval = Fn.huW (E*tau^3) (u*tau) (w*tau) := by
  simp only [huW,Fn.huW,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,Jet.ev_lin,evalomUW,evalzz,evalkk,evalzzW,evalkkW,evalbW]
theorem evalSW (E u w : ℝ) : (SW E u w).eval = Fn.SW (E*tau^3) (u*tau) (w*tau) := by
  simp only [SW,Fn.SW,Jet.ev_add,Jet.ev_mul,evalzzW,evalrs,evalzz,evalrsW]
theorem evalTW (E u w : ℝ) : (TW E u w).eval = Fn.TW (E*tau^3) (u*tau) (w*tau) := by
  simp only [TW,Fn.TW,Jet.ev_add,Jet.ev_mul,Jet.ev_const,Jet.ev_sq,evalxxW,evalxx]
theorem evalPU (E u w : ℝ) : (PU E u w).eval = Fn.PU (E*tau^3) (u*tau) (w*tau) := by
  simp only [PU,Fn.PU,Jet.ev_add,Jet.ev_const,Jet.ev_mul,Jet.ev_lin,Jet.ev_sq]
theorem evalomWU (E u w : ℝ) : (omWU E u w).eval = Fn.omWU (E*tau^3) (u*tau) (w*tau) := by
  simp only [omWU,Fn.omWU,Jet.ev_add,Jet.ev_mul,Jet.ev_sub,Jet.ev_const,Jet.ev_lin,Jet.ev_neg,evalzzU,evalzz]
theorem evalhwU (E u w : ℝ) : (hwU E u w).eval = Fn.hwU (E*tau^3) (u*tau) (w*tau) := by
  simp only [hwU,Fn.hwU,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,Jet.ev_const,Jet.ev_lin,evalomWU,evalzz,evalkk,evalzzU,evalkkU,evalbU]
theorem evalH0 (E u w : ℝ) : (H0 E u w).eval = Fn.H0 (E*tau^3) (u*tau) (w*tau) := by
  simp only [H0,Fn.H0,Jet.ev_sub,Jet.ev_mul,Jet.ev_add,evalS,evalPU,evalRW,evalPW,evalRU,evalB,evalhwU,evalhuW,evalSU,evalhw,evalSW,evalhu]
theorem evalH1 (E u w : ℝ) : (H1 E u w).eval = Fn.H1 (E*tau^3) (u*tau) (w*tau) := by
  simp only [H1,Fn.H1,Jet.ev_sub,Jet.ev_mul,Jet.ev_add,Jet.ev_const,evalS,evalsg,evalT,evalPU,evalPW,evalB,evalTU,evalTW,evalSU,evalSW]
theorem evalC (E u w : ℝ) : (C E u w).eval = Fn.C (E*tau^3) (u*tau) (w*tau) := by
  simp only [C,Fn.C,Jet.ev_add,Jet.ev_mul,Jet.ev_cub,evalll,evalH0,evalH1]
theorem evalspeed (E u w : ℝ) : (speed E u w).eval = Fn.speed (E*tau^3) (u*tau) (w*tau) := by
  simp only [speed,Fn.speed,Jet.ev_sub,Jet.ev_mul,Jet.ev_const,evalll,evalNUU,evalllU,evalNU]

structure Size (E u w : ℝ) : Prop where
  eps : |E| ≤ 1
  u : |u| ≤ 1
  w : |w| ≤ 1

private theorem sizec : Jet.Good 1 (Jet.const (Data.c:ℝ)) := Jet.Good.const_good (by
  have h : |Data.c| ≤ (10:ℚ)^20 := Data.c_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizee : Jet.Good 1 (Jet.const (Data.e:ℝ)) := Jet.Good.const_good (by
  have h : |Data.e| ≤ (10:ℚ)^20 := Data.e_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sized : Jet.Good 1 (Jet.const (Data.d:ℝ)) := Jet.Good.const_good (by rw [abs_le];constructor <;> linarith only [d_bounds.1,d_bounds.2])
private theorem size1 : Jet.Good 1 (Jet.const 1) := Jet.Good.const_good (by norm_num)
private theorem sizep : Jet.Good 1 (Jet.const (Data.p:ℝ)) := Jet.Good.const_good (by
  have h : |Data.p| ≤ (10:ℚ)^20 := Data.p_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizeq : Jet.Good 1 (Jet.const (Data.q:ℝ)) := Jet.Good.const_good (by
  have h : |Data.q| ≤ (10:ℚ)^20 := Data.q_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizeuU : Jet.Good 1 (Jet.const (Data.uU:ℝ)) := Jet.Good.const_good (by
  have h : |Data.uU| ≤ (10:ℚ)^20 := Data.uU_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizeuW : Jet.Good 1 (Jet.const (Data.uW:ℝ)) := Jet.Good.const_good (by
  have h : |Data.uW| ≤ (10:ℚ)^20 := Data.uW_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizegamma : Jet.Good 1 (Jet.const (Data.gamma:ℝ)) := Jet.Good.const_good (by
  have h : |Data.gamma| ≤ (10:ℚ)^20 := Data.gamma_size.trans (by norm_num)
  exact_mod_cast h)
private theorem size2 : Jet.Good 1 (Jet.const 2) := Jet.Good.const_good (by norm_num)
private theorem sizea2 : Jet.Good 1 (Jet.const (Data.a2:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a2| ≤ (10:ℚ)^20 := Data.a2_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizea5 : Jet.Good 1 (Jet.const (Data.a5:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a5| ≤ (10:ℚ)^20 := Data.a5_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizea3 : Jet.Good 1 (Jet.const (Data.a3:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a3| ≤ (10:ℚ)^20 := Data.a3_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizea4 : Jet.Good 1 (Jet.const (Data.a4:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a4| ≤ (10:ℚ)^20 := Data.a4_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizeg : Jet.Good 1 (Jet.const (Data.g:ℝ)) := Jet.Good.const_good (by
  have h : |Data.g| ≤ (10:ℚ)^20 := Data.g_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizea0 : Jet.Good 1 (Jet.const (Data.a0:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a0| ≤ (10:ℚ)^20 := Data.a0_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizea1 : Jet.Good 1 (Jet.const (Data.a1:ℝ)) := Jet.Good.const_good (by
  have h : |Data.a1| ≤ (10:ℚ)^20 := Data.a1_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizet0 : Jet.Good 1 (Jet.const (Data.t0:ℝ)) := Jet.Good.const_good (by
  have h : |Data.t0| ≤ (10:ℚ)^20 := Data.t0_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizet1 : Jet.Good 1 (Jet.const (Data.t1:ℝ)) := Jet.Good.const_good (by
  have h : |Data.t1| ≤ (10:ℚ)^20 := Data.t1_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizet3 : Jet.Good 1 (Jet.const (Data.t3:ℝ)) := Jet.Good.const_good (by
  have h : |Data.t3| ≤ (10:ℚ)^20 := Data.t3_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizet5 : Jet.Good 1 (Jet.const (Data.t5:ℝ)) := Jet.Good.const_good (by
  have h : |Data.t5| ≤ (10:ℚ)^20 := Data.t5_size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizer0 : Jet.Good 1 (Jet.const (Data.r0:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.1.trans (by norm_num))
private theorem sizer1 : Jet.Good 1 (Jet.const (Data.r1:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.2.1.trans (by norm_num))
private theorem sizer2 : Jet.Good 1 (Jet.const (Data.r2:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.2.2.1.trans (by norm_num))
private theorem sizes0 : Jet.Good 1 (Jet.const (Data.s0:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.2.2.2.1.trans (by norm_num))
private theorem sizes1 : Jet.Good 1 (Jet.const (Data.s1:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.2.2.2.2.1.trans (by norm_num))
private theorem sizes2 : Jet.Good 1 (Jet.const (Data.s2:ℝ)) := Jet.Good.const_good (Full77.CertReal.corr_abs.2.2.2.2.2.trans (by norm_num))
private theorem sizenu : Jet.Good 1 (Jet.const (Data.nu:ℝ)) := Jet.Good.const_good (by
  have hv : |Data.nu| ≤ (10:ℚ)^20 := by rw [abs_of_pos H.nug.1];exact H.nug.2.le.trans (by norm_num)
  exact_mod_cast hv)
private theorem sizez1 : Jet.Good 1 (Jet.const (H.z1:ℝ)) := Jet.Good.const_good (by
  have h : |H.z1| ≤ (10:ℚ)^20 := H.z1size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez2 : Jet.Good 1 (Jet.const (H.z2:ℝ)) := Jet.Good.const_good (by
  have h : |H.z2| ≤ (10:ℚ)^20 := H.z2size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez0 : Jet.Good 1 (Jet.const (H.z0:ℝ)) := Jet.Good.const_good (by
  have h : |H.z0| ≤ (10:ℚ)^20 := H.z0size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez3 : Jet.Good 1 (Jet.const (H.z3:ℝ)) := Jet.Good.const_good (by
  have h : |H.z3| ≤ (10:ℚ)^20 := H.z3size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez4 : Jet.Good 1 (Jet.const (H.z4:ℝ)) := Jet.Good.const_good (by
  have h : |H.z4| ≤ (10:ℚ)^20 := H.z4size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez5 : Jet.Good 1 (Jet.const (H.z5:ℝ)) := Jet.Good.const_good (by
  have h : |H.z5| ≤ (10:ℚ)^20 := H.z5size.trans (by norm_num)
  exact_mod_cast h)
private theorem sizez6 : Jet.Good 1 (Jet.const (H.z6:ℝ)) := Jet.Good.const_good (by
  have h : |H.z6| ≤ (10:ℚ)^20 := H.z6size.trans (by norm_num)
  exact_mod_cast h)
private theorem size3 : Jet.Good 1 (Jet.const 3) := Jet.Good.const_good (by norm_num)

namespace Size
set_option linter.unusedSectionVars false
variable {E u w : ℝ} (h : Size E u w)
include h
theorem goodxx : Jet.Good 3 (xx E u w) :=
  (Jet.Good.add (Jet.Good.mul (sizec) (Jet.Good.lin_good h.u)) (Jet.Good.mul (sizee) (Jet.Good.lin_good h.w)))
theorem goodyy : Jet.Good 3 (yy E u w) :=
  (Jet.Good.add (Jet.Good.mul (Jet.Good.neg (sizee)) (Jet.Good.lin_good h.u)) (Jet.Good.mul (sizec) (Jet.Good.lin_good h.w)))
theorem goodll : Jet.Good 4 (ll E u w) :=
  (Jet.Good.add (h.goodyy) (sized))
theorem goodzz : Jet.Good 3 (zz E u w) :=
  (Jet.Good.sub (Jet.Good.sub (size1) (Jet.Good.sq (Jet.Good.lin_good h.u))) (Jet.Good.sq (Jet.Good.lin_good h.w)))
theorem goodkk : Jet.Good 5 (kk E u w) :=
  (Jet.Good.sub (Jet.Good.sub (size1) (Jet.Good.mul (sizep) (Jet.Good.sq (Jet.Good.lin_good h.u)))) (Jet.Good.mul (sizeq) (Jet.Good.sq (Jet.Good.lin_good h.w))))
theorem goodrs : Jet.Good 6 (rs E u w) :=
  (Jet.Good.add (h.goodkk) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.mul (sizeuU) (Jet.Good.lin_good h.u)) (Jet.Good.mul (sizeuW) (Jet.Good.lin_good h.w)))))
theorem goodsg : Jet.Good 2 (sg E u w) :=
  (Jet.Good.mul (Jet.Good.cub_good h.eps) (sizegamma))
theorem goodS : Jet.Good 10 (S E u w) :=
  (Jet.Good.mul (h.goodzz) (h.goodrs))
theorem goodD : Jet.Good 15 (D E u w) :=
  (Jet.Good.mul (h.goodll) (h.goodS))
theorem goodzu : Jet.Good 2 (zu E u w) :=
  (Jet.Good.mul (Jet.Good.neg (size2)) (Jet.Good.lin_good h.u))
theorem goodzw : Jet.Good 2 (zw E u w) :=
  (Jet.Good.mul (Jet.Good.neg (size2)) (Jet.Good.lin_good h.w))
theorem goodru : Jet.Good 5 (ru E u w) :=
  (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (Jet.Good.neg (size2)) (sizep)) (Jet.Good.lin_good h.u)) (Jet.Good.mul (Jet.Good.cub_good h.eps) (sizeuU)))
theorem goodrw1 : Jet.Good 5 (rw1 E u w) :=
  (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (Jet.Good.neg (size2)) (sizeq)) (Jet.Good.lin_good h.w)) (Jet.Good.mul (Jet.Good.cub_good h.eps) (sizeuW)))
theorem goodomU : Jet.Good 12 (omU E u w) :=
  (Jet.Good.add (Jet.Good.sub (Jet.Good.mul (Jet.Good.mul (h.goodzz) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u)))) (Jet.Good.lin_good h.u)) (Jet.Good.add (Jet.Good.add (sizea3) (Jet.Good.mul (sizea4) (h.goodzz))) (Jet.Good.mul (sizea5) (Jet.Good.sq (h.goodzz))))) (Jet.Good.mul (Jet.Good.mul (Jet.Good.mul (size2) (sizeg)) (sizep)) (Jet.Good.lin_good h.u)))
theorem goodomW : Jet.Good 12 (omW E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (h.goodzz) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u)))) (Jet.Good.lin_good h.w)) (Jet.Good.add (Jet.Good.add (sizea0) (Jet.Good.mul (sizea1) (h.goodzz))) (Jet.Good.mul (sizea2) (Jet.Good.sq (h.goodzz))))) (Jet.Good.mul (Jet.Good.mul (Jet.Good.mul (size2) (sizeg)) (sizeq)) (Jet.Good.lin_good h.w)))
theorem goodT : Jet.Good 22 (T E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.add (sizet0) (Jet.Good.mul (sizet1) (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (sizet3) (Jet.Good.sq (h.goodxx))) (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (sizet5) (Jet.Good.sq (Jet.Good.sq (h.goodxx)))) (h.goodxx)))
theorem goodb : Jet.Good 17 (b E u w) :=
  (Jet.Good.mul (Jet.Good.neg (sizet5)) (Jet.Good.sq (Jet.Good.sq (h.goodxx))))
theorem goodhu : Jet.Good 22 (hu E u w) :=
  (Jet.Good.add (h.goodomU) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.mul (Jet.Good.lin_good h.w) (Jet.Good.add (Jet.Good.add (sizer0) (Jet.Good.mul (sizer1) (h.goodzz))) (Jet.Good.mul (sizer2) (h.goodkk)))) (Jet.Good.mul (sizec) (h.goodb)))))
theorem goodhw : Jet.Good 22 (hw E u w) :=
  (Jet.Good.add (h.goodomW) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.mul (Jet.Good.lin_good h.u) (Jet.Good.add (Jet.Good.add (sizes0) (Jet.Good.mul (sizes1) (h.goodzz))) (Jet.Good.mul (sizes2) (h.goodkk)))) (Jet.Good.mul (sizee) (h.goodb)))))
theorem goodRU : Jet.Good 26 (RU E u w) :=
  (Jet.Good.sub (Jet.Good.add (Jet.Good.mul (h.goodrs) (h.goodzu)) (Jet.Good.mul (Jet.Good.mul (sizenu) (h.goodzz)) (h.goodru))) (Jet.Good.mul (h.goodsg) (h.goodhu)))
theorem goodRW : Jet.Good 26 (RW E u w) :=
  (Jet.Good.sub (Jet.Good.add (Jet.Good.mul (h.goodrs) (h.goodzw)) (Jet.Good.mul (Jet.Good.mul (sizenu) (h.goodzz)) (h.goodrw1))) (Jet.Good.mul (h.goodsg) (h.goodhw)))
theorem goodNU : Jet.Good 32 (NU E u w) :=
  (Jet.Good.sub (Jet.Good.mul (h.goodll) (h.goodRU)) (Jet.Good.mul (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.sub (h.goodS) (Jet.Good.mul (h.goodsg) (h.goodT)))) (sizee)))
theorem goodP : Jet.Good 9 (P E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.mul (sizez1) (Jet.Good.lin_good h.u)) (Jet.Good.mul (sizez2) (Jet.Good.lin_good h.w))) (Jet.Good.mul (sizez0) (Jet.Good.add (Jet.Good.sq (Jet.Good.lin_good h.u)) (Jet.Good.sq (Jet.Good.lin_good h.w))))) (Jet.Good.mul (Jet.Good.mul (sizez3) (Jet.Good.sq (Jet.Good.lin_good h.u))) (Jet.Good.lin_good h.u))) (Jet.Good.mul (Jet.Good.mul (sizez4) (Jet.Good.sq (Jet.Good.lin_good h.u))) (Jet.Good.lin_good h.w))) (Jet.Good.mul (Jet.Good.mul (sizez5) (Jet.Good.lin_good h.u)) (Jet.Good.sq (Jet.Good.lin_good h.w)))) (Jet.Good.mul (Jet.Good.mul (sizez6) (Jet.Good.sq (Jet.Good.lin_good h.w))) (Jet.Good.lin_good h.w)))
theorem goodB : Jet.Good 13 (B E u w) :=
  (Jet.Good.add (size1) (Jet.Good.mul (h.goodsg) (h.goodP)))
theorem goodyyU : Jet.Good 1 (yyU E u w) :=
  (Jet.Good.neg (sizee))
theorem goodllU : Jet.Good 1 (llU E u w) :=
  (h.goodyyU)
theorem goodkkU : Jet.Good 4 (kkU E u w) :=
  (Jet.Good.neg (Jet.Good.mul (sizep) (Jet.Good.mul (size2) (Jet.Good.lin_good h.u))))
theorem goodrsU : Jet.Good 5 (rsU E u w) :=
  (Jet.Good.add (h.goodkkU) (Jet.Good.mul (Jet.Good.cub_good h.eps) (sizeuU)))
theorem goodzuU : Jet.Good 1 (zuU E u w) :=
  (Jet.Good.neg (size2))
theorem goodzzU : Jet.Good 2 (zzU E u w) :=
  (Jet.Good.neg (Jet.Good.mul (size2) (Jet.Good.lin_good h.u)))
theorem goodruU : Jet.Good 3 (ruU E u w) :=
  (Jet.Good.mul (Jet.Good.neg (size2)) (sizep))
theorem goodomUU : Jet.Good 13 (omUU E u w) :=
  (Jet.Good.add (Jet.Good.sub (Jet.Good.add (Jet.Good.mul (Jet.Good.add (Jet.Good.mul (h.goodzzU) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u)))) (Jet.Good.mul (h.goodzz) (Jet.Good.neg (sizea5)))) (Jet.Good.lin_good h.u)) (Jet.Good.mul (h.goodzz) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u))))) (Jet.Good.add (Jet.Good.mul (sizea4) (h.goodzzU)) (Jet.Good.mul (sizea5) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodzz)) (h.goodzzU))))) (Jet.Good.mul (Jet.Good.mul (size2) (sizeg)) (sizep)))
theorem goodxxU : Jet.Good 1 (xxU E u w) :=
  (sizec)
theorem goodbU : Jet.Good 19 (bU E u w) :=
  (Jet.Good.mul (Jet.Good.neg (sizet5)) (Jet.Good.mul (Jet.Good.mul (size2) (Jet.Good.sq (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxU))))
theorem goodhuU : Jet.Good 24 (huU E u w) :=
  (Jet.Good.add (h.goodomUU) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.mul (Jet.Good.lin_good h.w) (Jet.Good.add (Jet.Good.mul (sizer1) (h.goodzzU)) (Jet.Good.mul (sizer2) (h.goodkkU)))) (Jet.Good.mul (sizec) (h.goodbU)))))
theorem goodRUU : Jet.Good 28 (RUU E u w) :=
  (Jet.Good.sub (Jet.Good.add (Jet.Good.add (Jet.Good.mul (h.goodrsU) (h.goodzu)) (Jet.Good.mul (h.goodrs) (h.goodzuU))) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizenu) (h.goodzzU)) (h.goodru)) (Jet.Good.mul (Jet.Good.mul (sizenu) (h.goodzz)) (h.goodruU)))) (Jet.Good.mul (h.goodsg) (h.goodhuU)))
theorem goodSU : Jet.Good 10 (SU E u w) :=
  (Jet.Good.add (Jet.Good.mul (h.goodzzU) (h.goodrs)) (Jet.Good.mul (h.goodzz) (h.goodrsU)))
theorem goodTU : Jet.Good 25 (TU E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.mul (sizet1) (h.goodxxU)) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizet3) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxU))) (h.goodxx)) (Jet.Good.mul (Jet.Good.mul (sizet3) (Jet.Good.sq (h.goodxx))) (h.goodxxU)))) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizet5) (Jet.Good.mul (Jet.Good.mul (size2) (Jet.Good.sq (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxU)))) (h.goodxx)) (Jet.Good.mul (Jet.Good.mul (sizet5) (Jet.Good.sq (Jet.Good.sq (h.goodxx)))) (h.goodxxU))))
theorem goodNUU : Jet.Good 35 (NUU E u w) :=
  (Jet.Good.sub (Jet.Good.add (Jet.Good.mul (h.goodllU) (h.goodRU)) (Jet.Good.mul (h.goodll) (h.goodRUU))) (Jet.Good.mul (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.sub (h.goodSU) (Jet.Good.mul (h.goodsg) (h.goodTU)))) (sizee)))
theorem goodPW : Jet.Good 8 (PW E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (sizez2) (Jet.Good.mul (sizez0) (Jet.Good.mul (size2) (Jet.Good.lin_good h.w)))) (Jet.Good.mul (sizez4) (Jet.Good.sq (Jet.Good.lin_good h.u)))) (Jet.Good.mul (Jet.Good.mul (sizez5) (Jet.Good.lin_good h.u)) (Jet.Good.mul (size2) (Jet.Good.lin_good h.w)))) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizez6) (Jet.Good.mul (size2) (Jet.Good.lin_good h.w))) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizez6) (Jet.Good.sq (Jet.Good.lin_good h.w)))))
theorem goodkkW : Jet.Good 4 (kkW E u w) :=
  (Jet.Good.neg (Jet.Good.mul (sizeq) (Jet.Good.mul (size2) (Jet.Good.lin_good h.w))))
theorem goodrsW : Jet.Good 5 (rsW E u w) :=
  (Jet.Good.add (h.goodkkW) (Jet.Good.mul (Jet.Good.cub_good h.eps) (sizeuW)))
theorem goodzzW : Jet.Good 2 (zzW E u w) :=
  (Jet.Good.neg (Jet.Good.mul (size2) (Jet.Good.lin_good h.w)))
theorem goodomUW : Jet.Good 12 (omUW E u w) :=
  (Jet.Good.sub (Jet.Good.mul (Jet.Good.add (Jet.Good.mul (h.goodzzW) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u)))) (Jet.Good.mul (h.goodzz) (sizea2))) (Jet.Good.lin_good h.u)) (Jet.Good.add (Jet.Good.mul (sizea4) (h.goodzzW)) (Jet.Good.mul (sizea5) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodzz)) (h.goodzzW)))))
theorem goodxxW : Jet.Good 1 (xxW E u w) :=
  (sizee)
theorem goodbW : Jet.Good 19 (bW E u w) :=
  (Jet.Good.mul (Jet.Good.neg (sizet5)) (Jet.Good.mul (Jet.Good.mul (size2) (Jet.Good.sq (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxW))))
theorem goodhuW : Jet.Good 24 (huW E u w) :=
  (Jet.Good.add (h.goodomUW) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (sizer0) (Jet.Good.mul (sizer1) (h.goodzz))) (Jet.Good.mul (sizer2) (h.goodkk))) (Jet.Good.mul (Jet.Good.lin_good h.w) (Jet.Good.add (Jet.Good.mul (sizer1) (h.goodzzW)) (Jet.Good.mul (sizer2) (h.goodkkW))))) (Jet.Good.mul (sizec) (h.goodbW)))))
theorem goodSW : Jet.Good 10 (SW E u w) :=
  (Jet.Good.add (Jet.Good.mul (h.goodzzW) (h.goodrs)) (Jet.Good.mul (h.goodzz) (h.goodrsW)))
theorem goodTW : Jet.Good 25 (TW E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.mul (sizet1) (h.goodxxW)) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizet3) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxW))) (h.goodxx)) (Jet.Good.mul (Jet.Good.mul (sizet3) (Jet.Good.sq (h.goodxx))) (h.goodxxW)))) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizet5) (Jet.Good.mul (Jet.Good.mul (size2) (Jet.Good.sq (h.goodxx))) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodxx)) (h.goodxxW)))) (h.goodxx)) (Jet.Good.mul (Jet.Good.mul (sizet5) (Jet.Good.sq (Jet.Good.sq (h.goodxx)))) (h.goodxxW))))
theorem goodPU : Jet.Good 9 (PU E u w) :=
  (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (sizez1) (Jet.Good.mul (sizez0) (Jet.Good.mul (size2) (Jet.Good.lin_good h.u)))) (Jet.Good.add (Jet.Good.mul (Jet.Good.mul (sizez3) (Jet.Good.mul (size2) (Jet.Good.lin_good h.u))) (Jet.Good.lin_good h.u)) (Jet.Good.mul (sizez3) (Jet.Good.sq (Jet.Good.lin_good h.u))))) (Jet.Good.mul (Jet.Good.mul (sizez4) (Jet.Good.mul (size2) (Jet.Good.lin_good h.u))) (Jet.Good.lin_good h.w))) (Jet.Good.mul (sizez5) (Jet.Good.sq (Jet.Good.lin_good h.w))))
theorem goodomWU : Jet.Good 12 (omWU E u w) :=
  (Jet.Good.add (Jet.Good.mul (Jet.Good.add (Jet.Good.mul (h.goodzzU) (Jet.Good.sub (Jet.Good.mul (sizea2) (Jet.Good.lin_good h.w)) (Jet.Good.mul (sizea5) (Jet.Good.lin_good h.u)))) (Jet.Good.mul (h.goodzz) (Jet.Good.neg (sizea5)))) (Jet.Good.lin_good h.w)) (Jet.Good.add (Jet.Good.mul (sizea1) (h.goodzzU)) (Jet.Good.mul (sizea2) (Jet.Good.mul (Jet.Good.mul (size2) (h.goodzz)) (h.goodzzU)))))
theorem goodhwU : Jet.Good 24 (hwU E u w) :=
  (Jet.Good.add (h.goodomWU) (Jet.Good.mul (Jet.Good.cub_good h.eps) (Jet.Good.add (Jet.Good.add (Jet.Good.add (Jet.Good.add (sizes0) (Jet.Good.mul (sizes1) (h.goodzz))) (Jet.Good.mul (sizes2) (h.goodkk))) (Jet.Good.mul (Jet.Good.lin_good h.u) (Jet.Good.add (Jet.Good.mul (sizes1) (h.goodzzU)) (Jet.Good.mul (sizes2) (h.goodkkU))))) (Jet.Good.mul (sizee) (h.goodbU)))))
theorem goodH0 : Jet.Good 53 (H0 E u w) :=
  (Jet.Good.sub (Jet.Good.mul (h.goodS) (Jet.Good.sub (Jet.Good.mul (h.goodPU) (h.goodRW)) (Jet.Good.mul (h.goodPW) (h.goodRU)))) (Jet.Good.mul (h.goodB) (Jet.Good.add (Jet.Good.sub (Jet.Good.mul (h.goodS) (Jet.Good.sub (h.goodhwU) (h.goodhuW))) (Jet.Good.mul (h.goodSU) (h.goodhw))) (Jet.Good.mul (h.goodSW) (h.goodhu)))))
theorem goodH1 : Jet.Good 55 (H1 E u w) :=
  (Jet.Good.sub (Jet.Good.mul (Jet.Good.mul (h.goodS) (Jet.Good.sub (h.goodS) (Jet.Good.mul (h.goodsg) (h.goodT)))) (Jet.Good.add (Jet.Good.mul (h.goodPU) (sizec)) (Jet.Good.mul (h.goodPW) (sizee)))) (Jet.Good.mul (h.goodB) (Jet.Good.sub (Jet.Good.mul (h.goodS) (Jet.Good.add (Jet.Good.mul (sizec) (h.goodTU)) (Jet.Good.mul (sizee) (h.goodTW)))) (Jet.Good.mul (h.goodT) (Jet.Good.add (Jet.Good.mul (sizec) (h.goodSU)) (Jet.Good.mul (sizee) (h.goodSW)))))))
theorem goodC : Jet.Good 59 (C E u w) :=
  (Jet.Good.add (Jet.Good.mul (h.goodll) (h.goodH0)) (Jet.Good.mul (Jet.Good.cub_good h.eps) (h.goodH1)))
theorem goodspeed : Jet.Good 41 (speed E u w) :=
  (Jet.Good.sub (Jet.Good.mul (h.goodll) (h.goodNUU)) (Jet.Good.mul (Jet.Good.mul (size3) (h.goodllU)) (h.goodNU)))
end Size
end
end Whole77.Focus.J
