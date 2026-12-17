import Quartic77.Flow.Bounds

/-! Coefficients of the cubic local multiplier. -/
namespace Whole77.Focus.H
open Quartic77.Fixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def u : ℚ := Data.a0+Data.a1+Data.a2
def w : ℚ := Data.a3+Data.a4+Data.a5
def fu : ℚ := 1+Data.nu*Data.p
def fw : ℚ := 1+Data.nu*Data.q
def lu : ℚ := Data.a1+2*Data.a2
def lw : ℚ := Data.a4+2*Data.a5
def vu : ℚ := 2*Data.a1+5*Data.a2
def vw : ℚ := 2*Data.a4+5*Data.a5
def h1 : ℚ := 2*(1+Data.p)*u-vu
def h2 : ℚ := 2*(1+Data.q)*w-vw
def h3 : ℚ := -2*(1+Data.p)*lu-4*Data.p*u+(1+Data.p)*vu+5*Data.a2
def h4 : ℚ := -2*(1+Data.p)*Data.a5+2*(1+Data.q)*(Data.a5-lw)-2*(Data.p+Data.q)*w+(1+Data.p)*vw+5*Data.a5
def h5 : ℚ := 2*(1+Data.p)*(Data.a2-lu)-2*(Data.p+Data.q)*u-2*(1+Data.q)*Data.a2+(1+Data.q)*vu+5*Data.a2
def h6 : ℚ := -2*(1+Data.q)*lw-4*Data.q*w+(1+Data.q)*vw+5*Data.a5
def pp : ℚ := Data.p+Data.nu*Data.p+(1+Data.p)*fu
def pq : ℚ := Data.q+Data.nu*Data.p+(1+Data.q)*fu
def qp : ℚ := Data.p+Data.nu*Data.q+(1+Data.p)*fw
def qq : ℚ := Data.q+Data.nu*Data.q+(1+Data.q)*fw
def z1 : ℚ := -h2/(2*fw)
def z2 : ℚ := h1/(2*fu)
def z0 : ℚ := -Data.g/Data.nu
def z4 : ℚ := (h3+2*pp*z2)/(2*fu)
def z5 : ℚ := (2*qq*z1-h6)/(2*fw)
def z3 : ℚ := (2*qp*z1+4*fu*z5-h4)/(6*fw)
def z6 : ℚ := (2*pq*z2+4*fw*z4+h5)/(6*fu)
def foc : ℚ := Data.d*(z1*(Data.nu*Data.uW-Data.gamma*u)-z2*(Data.nu*Data.uU+Data.gamma*w)-
  (Data.s0+Data.s1+Data.s2-Data.r0-Data.r1-Data.r2)+Data.uU*u+Data.uW*w)+z1*Data.c+z2*Data.e-Data.t1

theorem focal : foc < -(1/10^10) := by decide +kernel
theorem fup : 0 < fu := by decide +kernel
theorem fwp : 0 < fw := by decide +kernel
theorem nug : 0 < Data.nu ∧ Data.nu < 1 := by decide +kernel
theorem z0size : |z0| ≤ 10^8 := by decide +kernel
theorem z1size : |z1| ≤ 10^8 := by decide +kernel
theorem z2size : |z2| ≤ 10^8 := by decide +kernel
theorem z3size : |z3| ≤ 10^8 := by decide +kernel
theorem z4size : |z4| ≤ 10^8 := by decide +kernel
theorem z5size : |z5| ≤ 10^8 := by decide +kernel
theorem z6size : |z6| ≤ 10^8 := by decide +kernel

end Whole77.Focus.H
