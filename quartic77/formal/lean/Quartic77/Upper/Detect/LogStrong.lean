import Quartic77.Upper.Detect.Crests

/-! Quadratic loss of height near a stationary axis value. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

theorem log_line {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y*(Real.log x-Real.log y) ≤ x-y := by
  have hv := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hv
  exact (mul_le_mul_of_nonneg_left hv hy.le).trans_eq (by field_simp)

theorem strong {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    y*(Real.log x-Real.log y)+(x-y)^2/4 ≤ x-y := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have hu : a^2=x := Real.sq_sqrt hx.le
  have hv : b^2=y := Real.sq_sqrt hy.le
  have hi := mul_le_mul_of_nonneg_left (log_line ha hb) hb.le
  have h₁ : y*(Real.log x-Real.log y) ≤ x-y-(a-b)^2 := by
    rw [←hu,←hv,Real.log_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [hi]
  have hh : (a+b)^2 ≤ 4 := by nlinarith only [hu,hv,hx',hy',sq_nonneg (a-b)]
  have h₂ : (x-y)^2 ≤ 4*(a-b)^2 := by
    rw [←hu,←hv,show (a^2-b^2)^2=(a+b)^2*(a-b)^2 by ring]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  linarith only [h₁,h₂]

def kZ (j : Bool) := ((par j:ℝ)-1)/2790
def M (j : Bool) := Real.log (Z j)+Real.log (kZ j)/m
theorem kzb (j : Bool) : 1/10^6 ≤ kZ j ∧ kZ j ≤ 1 := by
  unfold kZ
  constructor <;> linarith only [(par_b j).1,(par_b j).2]
theorem kzeq (j : Bool) : m*kZ j=(par j:ℝ)*Z j := by
  rw [Chart.m_eq,kZ]
  linarith only [zeq j]
theorem kline (j : Bool) : (par j:ℝ)*(1-Z j)-1=kZ j := by
  unfold kZ;linarith only [zeq j]
theorem zp (j : Bool) : 0 < Z j := (by norm_num : (0:ℝ) < 1/200).trans_le (zb j).1
theorem kzp (j : Bool) : 0 < kZ j := (by norm_num : (0:ℝ) < 1/10^6).trans_le (kzb j).1
theorem Qmax (x y : ℝ) : Q x y ≤ 1 := by
  change 1-(U x y)^2-(W x y)^2 ≤ 1
  linarith only [sq_nonneg (U x y),sq_nonneg (W x y)]

def transverse (j : Bool) := if j then U else W
def longitudinal (j : Bool) := if j then W else U
def gap (j : Bool) := (par j:ℝ)-(par (!j):ℝ)
theorem decomp (j : Bool) (x y : ℝ) :
    -K x y = (par j:ℝ)*(1-Q x y)-1-gap j*(transverse j x y)^2 := by
  change -(1-p*(U x y)^2-q*(W x y)^2) =
    (par j:ℝ)*(1-(1-(U x y)^2-(W x y)^2))-1-gap j*(transverse j x y)^2
  cases j <;> simp only [gap,transverse,par,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> ring

theorem parabola (j : Bool) {x y : ℝ} (hz : 0 < Q x y) (hk : K x y < 0) :
    (par j:ℝ)*(Z j*(f x y-M j)+(Q x y-Z j)^2/4) + gap j*(transverse j x y)^2 ≤ 0 := by
  have ha := strong hz (zp j) (Qmax x y) ((zb j).2.trans (by norm_num))
  have hb := log_line (neg_pos.mpr hk) (kzp j)
  rw [Real.log_neg_eq_log] at hb
  have hp : 0 ≤ (par j:ℝ) := by linarith only [(par_b j).1]
  have hc := mul_le_mul_of_nonneg_left ha hp
  have hd : (par j:ℝ)*Z j/m=kZ j := by rw [←kzeq,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  have he : (par j:ℝ)*Z j*(f x y-M j)=
      (par j:ℝ)*Z j*(Real.log (Q x y)-Real.log (Z j))+
        kZ j*(Real.log (K x y)-Real.log (kZ j)) := by
    rw [f,M]
    linear_combination (Real.log (K x y)-Real.log (kZ j))*hd
  linarith only [hc,hb,kline j,decomp j x y,he]

theorem shape (j : Bool) (x y : ℝ) : Q x y=1-(transverse j x y)^2-(longitudinal j x y)^2 := by
  change 1-(U x y)^2-(W x y)^2=_
  cases j
  · change _=1-(W x y)^2-(U x y)^2;ring
  · rfl
end Detect

end
end Quartic77.Upper
