import Quartic77.Upper.Full.FocusData

/-! Components of the multiplied one-form and its curl in the principal
axes. E is the perturbation size. D is the common denominator. -/
namespace Whole77.Focus.Fn
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
local macro "derclose" : tactic => `(tactic| all_goals (try dsimp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply]) <;> ring)
set_option linter.unusedVariables false

def xx (E u w : ℝ) : ℝ := (((Data.c:ℝ)*u)+((Data.e:ℝ)*w))
def yy (E u w : ℝ) : ℝ := (((-(Data.e:ℝ))*u)+((Data.c:ℝ)*w))
def ll (E u w : ℝ) : ℝ := (yy E u w+(Data.d:ℝ))
def zz (E u w : ℝ) : ℝ := ((1-(u)^2)-(w)^2)
def kk (E u w : ℝ) : ℝ := ((1-((Data.p:ℝ)*(u)^2))-((Data.q:ℝ)*(w)^2))
def rs (E u w : ℝ) : ℝ := (kk E u w+(E*(((Data.uU:ℝ)*u)+((Data.uW:ℝ)*w))))
def sg (E u w : ℝ) : ℝ := (E*(Data.gamma:ℝ))
def S (E u w : ℝ) : ℝ := (zz E u w*rs E u w)
def D (E u w : ℝ) : ℝ := (ll E u w*S E u w)
def zu (E u w : ℝ) : ℝ := ((-2)*u)
def zw (E u w : ℝ) : ℝ := ((-2)*w)
def ru (E u w : ℝ) : ℝ := ((((-2)*(Data.p:ℝ))*u)+(E*(Data.uU:ℝ)))
def rw1 (E u w : ℝ) : ℝ := ((((-2)*(Data.q:ℝ))*w)+(E*(Data.uW:ℝ)))
def omU (E u w : ℝ) : ℝ := ((((zz E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u)))*u)-(((Data.a3:ℝ)+((Data.a4:ℝ)*zz E u w))+((Data.a5:ℝ)*(zz E u w)^2)))+(((2*(Data.g:ℝ))*(Data.p:ℝ))*u))
def omW (E u w : ℝ) : ℝ := ((((zz E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u)))*w)+(((Data.a0:ℝ)+((Data.a1:ℝ)*zz E u w))+((Data.a2:ℝ)*(zz E u w)^2)))+(((2*(Data.g:ℝ))*(Data.q:ℝ))*w))
def T (E u w : ℝ) : ℝ := ((((Data.t0:ℝ)+((Data.t1:ℝ)*xx E u w))+(((Data.t3:ℝ)*(xx E u w)^2)*xx E u w))+(((Data.t5:ℝ)*((xx E u w)^2)^2)*xx E u w))
def b (E u w : ℝ) : ℝ := ((-(Data.t5:ℝ))*((xx E u w)^2)^2)
def hu (E u w : ℝ) : ℝ := (omU E u w+(E*((w*(((Data.r0:ℝ)+((Data.r1:ℝ)*zz E u w))+((Data.r2:ℝ)*kk E u w)))+((Data.c:ℝ)*b E u w))))
def hw (E u w : ℝ) : ℝ := (omW E u w+(E*((u*(((Data.s0:ℝ)+((Data.s1:ℝ)*zz E u w))+((Data.s2:ℝ)*kk E u w)))+((Data.e:ℝ)*b E u w))))
def RU (E u w : ℝ) : ℝ := (((rs E u w*zu E u w)+(((Data.nu:ℝ)*zz E u w)*ru E u w))-(sg E u w*hu E u w))
def RW (E u w : ℝ) : ℝ := (((rs E u w*zw E u w)+(((Data.nu:ℝ)*zz E u w)*rw1 E u w))-(sg E u w*hw E u w))
def NU (E u w : ℝ) : ℝ := ((ll E u w*RU E u w)-((E*(S E u w-(sg E u w*T E u w)))*(Data.e:ℝ)))
def NW (E u w : ℝ) : ℝ := ((ll E u w*RW E u w)+((E*(S E u w-(sg E u w*T E u w)))*(Data.c:ℝ)))
def P (E u w : ℝ) : ℝ := ((((((((H.z1:ℝ)*u)+((H.z2:ℝ)*w))+((H.z0:ℝ)*((u)^2+(w)^2)))+(((H.z3:ℝ)*(u)^2)*u))+(((H.z4:ℝ)*(u)^2)*w))+(((H.z5:ℝ)*u)*(w)^2))+(((H.z6:ℝ)*(w)^2)*w))
def B (E u w : ℝ) : ℝ := (1+(sg E u w*P E u w))
def A (E u w : ℝ) : ℝ := (B E u w*NU E u w)
def L3 (E u w : ℝ) : ℝ := ((ll E u w)^2*ll E u w)
def JN (E u w : ℝ) : ℝ := (B E u w*NW E u w)
def yyU (E u w : ℝ) : ℝ := (-(Data.e:ℝ))
def llU (E u w : ℝ) : ℝ := yyU E u w
def kkU (E u w : ℝ) : ℝ := (-((Data.p:ℝ)*(2*u)))
def rsU (E u w : ℝ) : ℝ := (kkU E u w+(E*(Data.uU:ℝ)))
def zuU (E u w : ℝ) : ℝ := (-2)
def zzU (E u w : ℝ) : ℝ := (-(2*u))
def ruU (E u w : ℝ) : ℝ := ((-2)*(Data.p:ℝ))
def omUU (E u w : ℝ) : ℝ := ((((((zzU E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u)))+(zz E u w*(-(Data.a5:ℝ))))*u)+(zz E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u))))-(((Data.a4:ℝ)*zzU E u w)+((Data.a5:ℝ)*((2*zz E u w)*zzU E u w))))+((2*(Data.g:ℝ))*(Data.p:ℝ)))
def xxU (E u w : ℝ) : ℝ := (Data.c:ℝ)
def bU (E u w : ℝ) : ℝ := ((-(Data.t5:ℝ))*((2*(xx E u w)^2)*((2*xx E u w)*xxU E u w)))
def huU (E u w : ℝ) : ℝ := (omUU E u w+(E*((w*(((Data.r1:ℝ)*zzU E u w)+((Data.r2:ℝ)*kkU E u w)))+((Data.c:ℝ)*bU E u w))))
def RUU (E u w : ℝ) : ℝ := ((((rsU E u w*zu E u w)+(rs E u w*zuU E u w))+((((Data.nu:ℝ)*zzU E u w)*ru E u w)+(((Data.nu:ℝ)*zz E u w)*ruU E u w)))-(sg E u w*huU E u w))
def SU (E u w : ℝ) : ℝ := ((zzU E u w*rs E u w)+(zz E u w*rsU E u w))
def TU (E u w : ℝ) : ℝ := ((((Data.t1:ℝ)*xxU E u w)+((((Data.t3:ℝ)*((2*xx E u w)*xxU E u w))*xx E u w)+(((Data.t3:ℝ)*(xx E u w)^2)*xxU E u w)))+((((Data.t5:ℝ)*((2*(xx E u w)^2)*((2*xx E u w)*xxU E u w)))*xx E u w)+(((Data.t5:ℝ)*((xx E u w)^2)^2)*xxU E u w)))
def NUU (E u w : ℝ) : ℝ := (((llU E u w*RU E u w)+(ll E u w*RUU E u w))-((E*(SU E u w-(sg E u w*TU E u w)))*(Data.e:ℝ)))
def PW (E u w : ℝ) : ℝ := (((((H.z2:ℝ)+((H.z0:ℝ)*(2*w)))+((H.z4:ℝ)*(u)^2))+(((H.z5:ℝ)*u)*(2*w)))+((((H.z6:ℝ)*(2*w))*w)+((H.z6:ℝ)*(w)^2)))
def BW (E u w : ℝ) : ℝ := (sg E u w*PW E u w)
def yyW (E u w : ℝ) : ℝ := (Data.c:ℝ)
def llW (E u w : ℝ) : ℝ := yyW E u w
def kkW (E u w : ℝ) : ℝ := (-((Data.q:ℝ)*(2*w)))
def rsW (E u w : ℝ) : ℝ := (kkW E u w+(E*(Data.uW:ℝ)))
def zzW (E u w : ℝ) : ℝ := (-(2*w))
def omUW (E u w : ℝ) : ℝ := ((((zzW E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u)))+(zz E u w*(Data.a2:ℝ)))*u)-(((Data.a4:ℝ)*zzW E u w)+((Data.a5:ℝ)*((2*zz E u w)*zzW E u w))))
def xxW (E u w : ℝ) : ℝ := (Data.e:ℝ)
def bW (E u w : ℝ) : ℝ := ((-(Data.t5:ℝ))*((2*(xx E u w)^2)*((2*xx E u w)*xxW E u w)))
def huW (E u w : ℝ) : ℝ := (omUW E u w+(E*(((((Data.r0:ℝ)+((Data.r1:ℝ)*zz E u w))+((Data.r2:ℝ)*kk E u w))+(w*(((Data.r1:ℝ)*zzW E u w)+((Data.r2:ℝ)*kkW E u w))))+((Data.c:ℝ)*bW E u w))))
def RUW (E u w : ℝ) : ℝ := (((rsW E u w*zu E u w)+(((Data.nu:ℝ)*zzW E u w)*ru E u w))-(sg E u w*huW E u w))
def SW (E u w : ℝ) : ℝ := ((zzW E u w*rs E u w)+(zz E u w*rsW E u w))
def TW (E u w : ℝ) : ℝ := ((((Data.t1:ℝ)*xxW E u w)+((((Data.t3:ℝ)*((2*xx E u w)*xxW E u w))*xx E u w)+(((Data.t3:ℝ)*(xx E u w)^2)*xxW E u w)))+((((Data.t5:ℝ)*((2*(xx E u w)^2)*((2*xx E u w)*xxW E u w)))*xx E u w)+(((Data.t5:ℝ)*((xx E u w)^2)^2)*xxW E u w)))
def NUW (E u w : ℝ) : ℝ := (((llW E u w*RU E u w)+(ll E u w*RUW E u w))-((E*(SW E u w-(sg E u w*TW E u w)))*(Data.e:ℝ)))
def AW (E u w : ℝ) : ℝ := ((BW E u w*NU E u w)+(B E u w*NUW E u w))
def PU (E u w : ℝ) : ℝ := (((((H.z1:ℝ)+((H.z0:ℝ)*(2*u)))+((((H.z3:ℝ)*(2*u))*u)+((H.z3:ℝ)*(u)^2)))+(((H.z4:ℝ)*(2*u))*w))+((H.z5:ℝ)*(w)^2))
def BU (E u w : ℝ) : ℝ := (sg E u w*PU E u w)
def omWU (E u w : ℝ) : ℝ := ((((zzU E u w*(((Data.a2:ℝ)*w)-((Data.a5:ℝ)*u)))+(zz E u w*(-(Data.a5:ℝ))))*w)+(((Data.a1:ℝ)*zzU E u w)+((Data.a2:ℝ)*((2*zz E u w)*zzU E u w))))
def hwU (E u w : ℝ) : ℝ := (omWU E u w+(E*(((((Data.s0:ℝ)+((Data.s1:ℝ)*zz E u w))+((Data.s2:ℝ)*kk E u w))+(u*(((Data.s1:ℝ)*zzU E u w)+((Data.s2:ℝ)*kkU E u w))))+((Data.e:ℝ)*bU E u w))))
def RWU (E u w : ℝ) : ℝ := (((rsU E u w*zw E u w)+(((Data.nu:ℝ)*zzU E u w)*rw1 E u w))-(sg E u w*hwU E u w))
def NWU (E u w : ℝ) : ℝ := (((llU E u w*RW E u w)+(ll E u w*RWU E u w))+((E*(SU E u w-(sg E u w*TU E u w)))*(Data.c:ℝ)))
def JNU (E u w : ℝ) : ℝ := ((BU E u w*NW E u w)+(B E u w*NWU E u w))
def DU (E u w : ℝ) : ℝ := ((llU E u w*S E u w)+(ll E u w*SU E u w))
def DW (E u w : ℝ) : ℝ := ((llW E u w*S E u w)+(ll E u w*SW E u w))
def L3U (E u w : ℝ) : ℝ := ((((2*ll E u w)*llU E u w)*ll E u w)+((ll E u w)^2*llU E u w))
def H0 (E u w : ℝ) : ℝ := ((S E u w*((PU E u w*RW E u w)-(PW E u w*RU E u w)))-(B E u w*(((S E u w*(hwU E u w-huW E u w))-(SU E u w*hw E u w))+(SW E u w*hu E u w))))
def H1 (E u w : ℝ) : ℝ := (((S E u w*(S E u w-(sg E u w*T E u w)))*((PU E u w*(Data.c:ℝ))+(PW E u w*(Data.e:ℝ))))-(B E u w*((S E u w*(((Data.c:ℝ)*TU E u w)+((Data.e:ℝ)*TW E u w)))-(T E u w*(((Data.c:ℝ)*SU E u w)+((Data.e:ℝ)*SW E u w))))))
def C (E u w : ℝ) : ℝ := ((ll E u w*H0 E u w)+(E*H1 E u w))
def speed (E u w : ℝ) : ℝ := ((ll E u w*NUU E u w)-((3*llU E u w)*NU E u w))

theorem deryyu (E u w : ℝ) : HasDerivAt (fun u => yy E u w) (yyU E u w) u := by
  apply ((((hasDerivAt_const u ((Data.e:ℝ):ℝ)).neg).mul (hasDerivAt_id' u)).add ((hasDerivAt_const u ((Data.c:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ)))).congr_deriv
  unfold yyU
  derclose
theorem derllu (E u w : ℝ) : HasDerivAt (fun u => ll E u w) (llU E u w) u := by
  apply ((deryyu E u w).add (hasDerivAt_const u ((Data.d:ℝ):ℝ))).congr_deriv
  unfold llU
  derclose
theorem derkku (E u w : ℝ) : HasDerivAt (fun u => kk E u w) (kkU E u w) u := by
  apply (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_const u ((Data.p:ℝ):ℝ)).mul ((hasDerivAt_id' u).pow 2))).sub ((hasDerivAt_const u ((Data.q:ℝ):ℝ)).mul ((hasDerivAt_const u (w:ℝ)).pow 2))).congr_deriv
  unfold kkU
  derclose
theorem derrsu (E u w : ℝ) : HasDerivAt (fun u => rs E u w) (rsU E u w) u := by
  apply ((derkku E u w).add ((hasDerivAt_const u (E:ℝ)).mul (((hasDerivAt_const u ((Data.uU:ℝ):ℝ)).mul (hasDerivAt_id' u)).add ((hasDerivAt_const u ((Data.uW:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ)))))).congr_deriv
  unfold rsU
  derclose
theorem derzuu (E u w : ℝ) : HasDerivAt (fun u => zu E u w) (zuU E u w) u := by
  apply (((hasDerivAt_const u (2:ℝ)).neg).mul (hasDerivAt_id' u)).congr_deriv
  unfold zuU
  derclose
theorem derzzu (E u w : ℝ) : HasDerivAt (fun u => zz E u w) (zzU E u w) u := by
  apply (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).pow 2)).sub ((hasDerivAt_const u (w:ℝ)).pow 2)).congr_deriv
  unfold zzU
  derclose
theorem derruu (E u w : ℝ) : HasDerivAt (fun u => ru E u w) (ruU E u w) u := by
  apply (((((hasDerivAt_const u (2:ℝ)).neg).mul (hasDerivAt_const u ((Data.p:ℝ):ℝ))).mul (hasDerivAt_id' u)).add ((hasDerivAt_const u (E:ℝ)).mul (hasDerivAt_const u ((Data.uU:ℝ):ℝ)))).congr_deriv
  unfold ruU
  derclose
theorem dersgu (E u w : ℝ) : HasDerivAt (fun u => sg E u w) 0 u := by
  apply ((hasDerivAt_const u (E:ℝ)).mul (hasDerivAt_const u ((Data.gamma:ℝ):ℝ))).congr_deriv
  derclose
theorem deromUu (E u w : ℝ) : HasDerivAt (fun u => omU E u w) (omUU E u w) u := by
  apply (((((derzzu E u w).mul (((hasDerivAt_const u ((Data.a2:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ))).sub ((hasDerivAt_const u ((Data.a5:ℝ):ℝ)).mul (hasDerivAt_id' u)))).mul (hasDerivAt_id' u)).sub (((hasDerivAt_const u ((Data.a3:ℝ):ℝ)).add ((hasDerivAt_const u ((Data.a4:ℝ):ℝ)).mul (derzzu E u w))).add ((hasDerivAt_const u ((Data.a5:ℝ):ℝ)).mul ((derzzu E u w).pow 2)))).add ((((hasDerivAt_const u (2:ℝ)).mul (hasDerivAt_const u ((Data.g:ℝ):ℝ))).mul (hasDerivAt_const u ((Data.p:ℝ):ℝ))).mul (hasDerivAt_id' u))).congr_deriv
  unfold omUU
  derclose
theorem derxxu (E u w : ℝ) : HasDerivAt (fun u => xx E u w) (xxU E u w) u := by
  apply (((hasDerivAt_const u ((Data.c:ℝ):ℝ)).mul (hasDerivAt_id' u)).add ((hasDerivAt_const u ((Data.e:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ)))).congr_deriv
  unfold xxU
  derclose
theorem derbu (E u w : ℝ) : HasDerivAt (fun u => b E u w) (bU E u w) u := by
  apply (((hasDerivAt_const u ((Data.t5:ℝ):ℝ)).neg).mul (((derxxu E u w).pow 2).pow 2)).congr_deriv
  unfold bU
  derclose
theorem derhuu (E u w : ℝ) : HasDerivAt (fun u => hu E u w) (huU E u w) u := by
  apply ((deromUu E u w).add ((hasDerivAt_const u (E:ℝ)).mul (((hasDerivAt_const u (w:ℝ)).mul (((hasDerivAt_const u ((Data.r0:ℝ):ℝ)).add ((hasDerivAt_const u ((Data.r1:ℝ):ℝ)).mul (derzzu E u w))).add ((hasDerivAt_const u ((Data.r2:ℝ):ℝ)).mul (derkku E u w)))).add ((hasDerivAt_const u ((Data.c:ℝ):ℝ)).mul (derbu E u w))))).congr_deriv
  unfold huU
  derclose
theorem derRUu (E u w : ℝ) : HasDerivAt (fun u => RU E u w) (RUU E u w) u := by
  apply ((((derrsu E u w).mul (derzuu E u w)).add (((hasDerivAt_const u ((Data.nu:ℝ):ℝ)).mul (derzzu E u w)).mul (derruu E u w))).sub ((dersgu E u w).mul (derhuu E u w))).congr_deriv
  unfold RUU
  derclose
theorem derSu (E u w : ℝ) : HasDerivAt (fun u => S E u w) (SU E u w) u := by
  apply ((derzzu E u w).mul (derrsu E u w)).congr_deriv
  unfold SU
  derclose
theorem derTu (E u w : ℝ) : HasDerivAt (fun u => T E u w) (TU E u w) u := by
  apply ((((hasDerivAt_const u ((Data.t0:ℝ):ℝ)).add ((hasDerivAt_const u ((Data.t1:ℝ):ℝ)).mul (derxxu E u w))).add (((hasDerivAt_const u ((Data.t3:ℝ):ℝ)).mul ((derxxu E u w).pow 2)).mul (derxxu E u w))).add (((hasDerivAt_const u ((Data.t5:ℝ):ℝ)).mul (((derxxu E u w).pow 2).pow 2)).mul (derxxu E u w))).congr_deriv
  unfold TU
  derclose
theorem derNUu (E u w : ℝ) : HasDerivAt (fun u => NU E u w) (NUU E u w) u := by
  apply (((derllu E u w).mul (derRUu E u w)).sub (((hasDerivAt_const u (E:ℝ)).mul ((derSu E u w).sub ((dersgu E u w).mul (derTu E u w)))).mul (hasDerivAt_const u ((Data.e:ℝ):ℝ)))).congr_deriv
  unfold NUU
  derclose
theorem dersgw (E u w : ℝ) : HasDerivAt (fun w => sg E u w) 0 w := by
  apply ((hasDerivAt_const w (E:ℝ)).mul (hasDerivAt_const w ((Data.gamma:ℝ):ℝ))).congr_deriv
  derclose
theorem derPw (E u w : ℝ) : HasDerivAt (fun w => P E u w) (PW E u w) w := by
  apply ((((((((hasDerivAt_const w ((H.z1:ℝ):ℝ)).mul (hasDerivAt_const w (u:ℝ))).add ((hasDerivAt_const w ((H.z2:ℝ):ℝ)).mul (hasDerivAt_id' w))).add ((hasDerivAt_const w ((H.z0:ℝ):ℝ)).mul (((hasDerivAt_const w (u:ℝ)).pow 2).add ((hasDerivAt_id' w).pow 2)))).add (((hasDerivAt_const w ((H.z3:ℝ):ℝ)).mul ((hasDerivAt_const w (u:ℝ)).pow 2)).mul (hasDerivAt_const w (u:ℝ)))).add (((hasDerivAt_const w ((H.z4:ℝ):ℝ)).mul ((hasDerivAt_const w (u:ℝ)).pow 2)).mul (hasDerivAt_id' w))).add (((hasDerivAt_const w ((H.z5:ℝ):ℝ)).mul (hasDerivAt_const w (u:ℝ))).mul ((hasDerivAt_id' w).pow 2))).add (((hasDerivAt_const w ((H.z6:ℝ):ℝ)).mul ((hasDerivAt_id' w).pow 2)).mul (hasDerivAt_id' w))).congr_deriv
  unfold PW
  derclose
theorem derBw (E u w : ℝ) : HasDerivAt (fun w => B E u w) (BW E u w) w := by
  apply ((hasDerivAt_const w (1:ℝ)).add ((dersgw E u w).mul (derPw E u w))).congr_deriv
  unfold BW
  derclose
theorem deryyw (E u w : ℝ) : HasDerivAt (fun w => yy E u w) (yyW E u w) w := by
  apply ((((hasDerivAt_const w ((Data.e:ℝ):ℝ)).neg).mul (hasDerivAt_const w (u:ℝ))).add ((hasDerivAt_const w ((Data.c:ℝ):ℝ)).mul (hasDerivAt_id' w))).congr_deriv
  unfold yyW
  derclose
theorem derllw (E u w : ℝ) : HasDerivAt (fun w => ll E u w) (llW E u w) w := by
  apply ((deryyw E u w).add (hasDerivAt_const w ((Data.d:ℝ):ℝ))).congr_deriv
  unfold llW
  derclose
theorem derkkw (E u w : ℝ) : HasDerivAt (fun w => kk E u w) (kkW E u w) w := by
  apply (((hasDerivAt_const w (1:ℝ)).sub ((hasDerivAt_const w ((Data.p:ℝ):ℝ)).mul ((hasDerivAt_const w (u:ℝ)).pow 2))).sub ((hasDerivAt_const w ((Data.q:ℝ):ℝ)).mul ((hasDerivAt_id' w).pow 2))).congr_deriv
  unfold kkW
  derclose
theorem derrsw (E u w : ℝ) : HasDerivAt (fun w => rs E u w) (rsW E u w) w := by
  apply ((derkkw E u w).add ((hasDerivAt_const w (E:ℝ)).mul (((hasDerivAt_const w ((Data.uU:ℝ):ℝ)).mul (hasDerivAt_const w (u:ℝ))).add ((hasDerivAt_const w ((Data.uW:ℝ):ℝ)).mul (hasDerivAt_id' w))))).congr_deriv
  unfold rsW
  derclose
theorem derzuw (E u w : ℝ) : HasDerivAt (fun w => zu E u w) 0 w := by
  apply (((hasDerivAt_const w (2:ℝ)).neg).mul (hasDerivAt_const w (u:ℝ))).congr_deriv
  derclose
theorem derzzw (E u w : ℝ) : HasDerivAt (fun w => zz E u w) (zzW E u w) w := by
  apply (((hasDerivAt_const w (1:ℝ)).sub ((hasDerivAt_const w (u:ℝ)).pow 2)).sub ((hasDerivAt_id' w).pow 2)).congr_deriv
  unfold zzW
  derclose
theorem derruw (E u w : ℝ) : HasDerivAt (fun w => ru E u w) 0 w := by
  apply (((((hasDerivAt_const w (2:ℝ)).neg).mul (hasDerivAt_const w ((Data.p:ℝ):ℝ))).mul (hasDerivAt_const w (u:ℝ))).add ((hasDerivAt_const w (E:ℝ)).mul (hasDerivAt_const w ((Data.uU:ℝ):ℝ)))).congr_deriv
  derclose
theorem deromUw (E u w : ℝ) : HasDerivAt (fun w => omU E u w) (omUW E u w) w := by
  apply (((((derzzw E u w).mul (((hasDerivAt_const w ((Data.a2:ℝ):ℝ)).mul (hasDerivAt_id' w)).sub ((hasDerivAt_const w ((Data.a5:ℝ):ℝ)).mul (hasDerivAt_const w (u:ℝ))))).mul (hasDerivAt_const w (u:ℝ))).sub (((hasDerivAt_const w ((Data.a3:ℝ):ℝ)).add ((hasDerivAt_const w ((Data.a4:ℝ):ℝ)).mul (derzzw E u w))).add ((hasDerivAt_const w ((Data.a5:ℝ):ℝ)).mul ((derzzw E u w).pow 2)))).add ((((hasDerivAt_const w (2:ℝ)).mul (hasDerivAt_const w ((Data.g:ℝ):ℝ))).mul (hasDerivAt_const w ((Data.p:ℝ):ℝ))).mul (hasDerivAt_const w (u:ℝ)))).congr_deriv
  unfold omUW
  derclose
theorem derxxw (E u w : ℝ) : HasDerivAt (fun w => xx E u w) (xxW E u w) w := by
  apply (((hasDerivAt_const w ((Data.c:ℝ):ℝ)).mul (hasDerivAt_const w (u:ℝ))).add ((hasDerivAt_const w ((Data.e:ℝ):ℝ)).mul (hasDerivAt_id' w))).congr_deriv
  unfold xxW
  derclose
theorem derbw (E u w : ℝ) : HasDerivAt (fun w => b E u w) (bW E u w) w := by
  apply (((hasDerivAt_const w ((Data.t5:ℝ):ℝ)).neg).mul (((derxxw E u w).pow 2).pow 2)).congr_deriv
  unfold bW
  derclose
theorem derhuw (E u w : ℝ) : HasDerivAt (fun w => hu E u w) (huW E u w) w := by
  apply ((deromUw E u w).add ((hasDerivAt_const w (E:ℝ)).mul (((hasDerivAt_id' w).mul (((hasDerivAt_const w ((Data.r0:ℝ):ℝ)).add ((hasDerivAt_const w ((Data.r1:ℝ):ℝ)).mul (derzzw E u w))).add ((hasDerivAt_const w ((Data.r2:ℝ):ℝ)).mul (derkkw E u w)))).add ((hasDerivAt_const w ((Data.c:ℝ):ℝ)).mul (derbw E u w))))).congr_deriv
  unfold huW
  derclose
theorem derRUw (E u w : ℝ) : HasDerivAt (fun w => RU E u w) (RUW E u w) w := by
  apply ((((derrsw E u w).mul (derzuw E u w)).add (((hasDerivAt_const w ((Data.nu:ℝ):ℝ)).mul (derzzw E u w)).mul (derruw E u w))).sub ((dersgw E u w).mul (derhuw E u w))).congr_deriv
  unfold RUW
  derclose
theorem derSw (E u w : ℝ) : HasDerivAt (fun w => S E u w) (SW E u w) w := by
  apply ((derzzw E u w).mul (derrsw E u w)).congr_deriv
  unfold SW
  derclose
theorem derTw (E u w : ℝ) : HasDerivAt (fun w => T E u w) (TW E u w) w := by
  apply ((((hasDerivAt_const w ((Data.t0:ℝ):ℝ)).add ((hasDerivAt_const w ((Data.t1:ℝ):ℝ)).mul (derxxw E u w))).add (((hasDerivAt_const w ((Data.t3:ℝ):ℝ)).mul ((derxxw E u w).pow 2)).mul (derxxw E u w))).add (((hasDerivAt_const w ((Data.t5:ℝ):ℝ)).mul (((derxxw E u w).pow 2).pow 2)).mul (derxxw E u w))).congr_deriv
  unfold TW
  derclose
theorem derNUw (E u w : ℝ) : HasDerivAt (fun w => NU E u w) (NUW E u w) w := by
  apply (((derllw E u w).mul (derRUw E u w)).sub (((hasDerivAt_const w (E:ℝ)).mul ((derSw E u w).sub ((dersgw E u w).mul (derTw E u w)))).mul (hasDerivAt_const w ((Data.e:ℝ):ℝ)))).congr_deriv
  unfold NUW
  derclose
theorem derAw (E u w : ℝ) : HasDerivAt (fun w => A E u w) (AW E u w) w := by
  apply ((derBw E u w).mul (derNUw E u w)).congr_deriv
  unfold AW
  derclose
theorem derPu (E u w : ℝ) : HasDerivAt (fun u => P E u w) (PU E u w) u := by
  apply ((((((((hasDerivAt_const u ((H.z1:ℝ):ℝ)).mul (hasDerivAt_id' u)).add ((hasDerivAt_const u ((H.z2:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ)))).add ((hasDerivAt_const u ((H.z0:ℝ):ℝ)).mul (((hasDerivAt_id' u).pow 2).add ((hasDerivAt_const u (w:ℝ)).pow 2)))).add (((hasDerivAt_const u ((H.z3:ℝ):ℝ)).mul ((hasDerivAt_id' u).pow 2)).mul (hasDerivAt_id' u))).add (((hasDerivAt_const u ((H.z4:ℝ):ℝ)).mul ((hasDerivAt_id' u).pow 2)).mul (hasDerivAt_const u (w:ℝ)))).add (((hasDerivAt_const u ((H.z5:ℝ):ℝ)).mul (hasDerivAt_id' u)).mul ((hasDerivAt_const u (w:ℝ)).pow 2))).add (((hasDerivAt_const u ((H.z6:ℝ):ℝ)).mul ((hasDerivAt_const u (w:ℝ)).pow 2)).mul (hasDerivAt_const u (w:ℝ)))).congr_deriv
  unfold PU
  derclose
theorem derBu (E u w : ℝ) : HasDerivAt (fun u => B E u w) (BU E u w) u := by
  apply ((hasDerivAt_const u (1:ℝ)).add ((dersgu E u w).mul (derPu E u w))).congr_deriv
  unfold BU
  derclose
theorem derzwu (E u w : ℝ) : HasDerivAt (fun u => zw E u w) 0 u := by
  apply (((hasDerivAt_const u (2:ℝ)).neg).mul (hasDerivAt_const u (w:ℝ))).congr_deriv
  derclose
theorem derrw1u (E u w : ℝ) : HasDerivAt (fun u => rw1 E u w) 0 u := by
  apply (((((hasDerivAt_const u (2:ℝ)).neg).mul (hasDerivAt_const u ((Data.q:ℝ):ℝ))).mul (hasDerivAt_const u (w:ℝ))).add ((hasDerivAt_const u (E:ℝ)).mul (hasDerivAt_const u ((Data.uW:ℝ):ℝ)))).congr_deriv
  derclose
theorem deromWu (E u w : ℝ) : HasDerivAt (fun u => omW E u w) (omWU E u w) u := by
  apply (((((derzzu E u w).mul (((hasDerivAt_const u ((Data.a2:ℝ):ℝ)).mul (hasDerivAt_const u (w:ℝ))).sub ((hasDerivAt_const u ((Data.a5:ℝ):ℝ)).mul (hasDerivAt_id' u)))).mul (hasDerivAt_const u (w:ℝ))).add (((hasDerivAt_const u ((Data.a0:ℝ):ℝ)).add ((hasDerivAt_const u ((Data.a1:ℝ):ℝ)).mul (derzzu E u w))).add ((hasDerivAt_const u ((Data.a2:ℝ):ℝ)).mul ((derzzu E u w).pow 2)))).add ((((hasDerivAt_const u (2:ℝ)).mul (hasDerivAt_const u ((Data.g:ℝ):ℝ))).mul (hasDerivAt_const u ((Data.q:ℝ):ℝ))).mul (hasDerivAt_const u (w:ℝ)))).congr_deriv
  unfold omWU
  derclose
theorem derhwu (E u w : ℝ) : HasDerivAt (fun u => hw E u w) (hwU E u w) u := by
  apply ((deromWu E u w).add ((hasDerivAt_const u (E:ℝ)).mul (((hasDerivAt_id' u).mul (((hasDerivAt_const u ((Data.s0:ℝ):ℝ)).add ((hasDerivAt_const u ((Data.s1:ℝ):ℝ)).mul (derzzu E u w))).add ((hasDerivAt_const u ((Data.s2:ℝ):ℝ)).mul (derkku E u w)))).add ((hasDerivAt_const u ((Data.e:ℝ):ℝ)).mul (derbu E u w))))).congr_deriv
  unfold hwU
  derclose
theorem derRWu (E u w : ℝ) : HasDerivAt (fun u => RW E u w) (RWU E u w) u := by
  apply ((((derrsu E u w).mul (derzwu E u w)).add (((hasDerivAt_const u ((Data.nu:ℝ):ℝ)).mul (derzzu E u w)).mul (derrw1u E u w))).sub ((dersgu E u w).mul (derhwu E u w))).congr_deriv
  unfold RWU
  derclose
theorem derNWu (E u w : ℝ) : HasDerivAt (fun u => NW E u w) (NWU E u w) u := by
  apply (((derllu E u w).mul (derRWu E u w)).add (((hasDerivAt_const u (E:ℝ)).mul ((derSu E u w).sub ((dersgu E u w).mul (derTu E u w)))).mul (hasDerivAt_const u ((Data.c:ℝ):ℝ)))).congr_deriv
  unfold NWU
  derclose
theorem derJNu (E u w : ℝ) : HasDerivAt (fun u => JN E u w) (JNU E u w) u := by
  apply ((derBu E u w).mul (derNWu E u w)).congr_deriv
  unfold JNU
  derclose
theorem derDu (E u w : ℝ) : HasDerivAt (fun u => D E u w) (DU E u w) u := by
  apply ((derllu E u w).mul (derSu E u w)).congr_deriv
  unfold DU
  derclose
theorem derDw (E u w : ℝ) : HasDerivAt (fun w => D E u w) (DW E u w) w := by
  apply ((derllw E u w).mul (derSw E u w)).congr_deriv
  unfold DW
  derclose
theorem derL3u (E u w : ℝ) : HasDerivAt (fun u => L3 E u w) (L3U E u w) u := by
  apply (((derllu E u w).pow 2).mul (derllu E u w)).congr_deriv
  unfold L3U
  derclose

end
end Whole77.Focus.Fn
