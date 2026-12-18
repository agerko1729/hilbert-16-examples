import Quartic77.Upper.Detect.Directions
import Quartic77.Upper.Detect.WallSpot

/-! A small transverse coordinate and a stationary longitudinal force imply a height near the corresponding critical value. -/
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

open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
variable {Γ : Set Plane} {l : ChartLoop Γ} {F x y : ℝ}
def force (j : Bool) (x y : ℝ) := K x y+(par j:ℝ)/m*Q x y
theorem force_eq (j : Bool) (x y : ℝ) : m*force j x y =
    2790*(par j:ℝ)*(Q x y-Z j)+m*gap j*(transverse j x y)^2 := by
  unfold force
  rw [Chart.m_eq]
  linear_combination zeq j - 2789*decomp j x y

theorem Spot.critical (h : Spot F x y) (j : Bool) (hg : clip ≤ |L y|)
    (ht : |transverse j x y| ≤ 1/10^100) (hv : |force j x y| ≤ 1/10^100) :
    M j-1/10^80 ≤ F := by
  have hp := par_b j
  have hd : |gap j| ≤ 11 := by
    rw [gap,abs_le];constructor <;> linarith only [hp.1,hp.2,(par_b (!j)).1,(par_b (!j)).2]
  have hb : |gap j*(transverse j x y)^2| ≤ 1/10^100 :=
    (hd ⊗ᵦ powB ht 2).trans (by norm_num)
  have hu := force_eq j x y
  rw [Chart.m_eq] at hu
  have he : |(par j:ℝ)*(Q x y-Z j)| ≤ 1/10^99 := by
    rw [abs_le]
    constructor <;> linarith only [hu,(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  have hk : |-K x y-kZ j| ≤ 1/10^98 := by
    rw [abs_le]
    constructor <;> linarith only [decomp j x y,kline j,(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  rw [abs_mul,abs_of_pos (by linarith only [hp.1])] at he
  have hq : |Q x y-Z j| ≤ 1/10^99 :=
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hp.1])).trans he
  have lg {u v : ℝ} (hr : |u-v| ≤ 1/10^98) (hr' : 1/10^6 ≤ v) :
      -(1/10^85) ≤ Real.log u-Real.log v := by
    have ha := Clear.log_change (by norm_num : (0:ℝ)<1/10^7)
      (show 1/10^7 ≤ u by linarith only [hr',(abs_le.mp hr).1])
      (show 1/10^7 ≤ v by linarith only [hr'])
    linarith only [ha,hr,neg_le_abs (Real.log u-Real.log v)]
  have hl := lg hk (kzb j).1
  rw [Real.log_neg_eq_log] at hl
  have hh := lg (hq.trans (by norm_num)) ((by norm_num : (1:ℝ)/10^6 ≤ 1/200).trans (zb j).1)
  have ha := (abs_le.mp (h.reg (tiny.trans hg))).2
  rw [f,Chart.m_eq] at ha
  rw [M,Chart.m_eq]
  linarith only [hl,hh,ha,db']

theorem Spot.u_clear (h : Spot F x y) (ht : |U x y| ≤ 1/10^100) : clip < |L y| := by
  by_contra! hg
  obtain ⟨j,hj⟩ := h.side hg
  have hu := (h.full hg hj).1
  cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hu <;>
    linarith only [hu,(abs_le.mp ht).1,(abs_le.mp ht).2]

theorem Spot.u_tube (h : Spot F x y) (ht : |U x y| ≤ 1/10^100) : 308/1000 ≤ |W x y| := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hi
  have hu := mul_le_mul_of_nonneg_right Chart.p_bounds.2.le (sq_nonneg (U x y))
  have hw := mul_le_mul_of_nonneg_right Chart.q_bounds.2.le (sq_nonneg (W x y))
  have hk := h.negative
  change 1-p*(U x y)^2-q*(W x y)^2 < 0 at hk
  nlinarith only [hk,hi,hu,hw,sq_abs (W x y),abs_nonneg (W x y)]

theorem Spot.u_speed (h : Spot F x y) (ht : |U x y| ≤ 1/10^100)
    (hp : F < M true-1/10^80) : 0 < gw x y*aw x y := by
  have hg := (h.u_clear ht).le
  have hh : 1/10^100 < |force true x y| :=
    lt_of_not_ge (fun hu => hp.not_ge (h.critical true hg ht hu))
  have hv : 1/10^101 ≤ |gw x y| := by
    change _ ≤ |-2*W x y*force true x y|
    rw [abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num]
    have he := mul_le_mul (h.u_tube ht) hh.le (by norm_num) (abs_nonneg _)
    linarith only [he]
  have hc : |aw x y-gw x y| < 1/10^101 := by
    rw [←dec_inv]
    exact (h.awB hg).trans_lt (dd (by decide))
  rcases le_total 0 (gw x y) with hb|hb
  · rw [abs_of_nonneg hb] at hv
    exact mul_pos (by linarith only [hv]) (by linarith only [hv,(abs_lt.mp hc).1])
  rw [abs_of_nonpos hb] at hv
  exact mul_pos_of_neg_of_neg (by linarith only [hv]) (by linarith only [hv,(abs_lt.mp hc).2])
end Detect

end
end Quartic77.Upper
