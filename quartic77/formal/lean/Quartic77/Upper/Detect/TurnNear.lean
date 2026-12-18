import Quartic77.Upper.Detect.Rotation
import Quartic77.Upper.Detect.Kernels

/-! Distance of an axis crossing from its nominal turning point. -/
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

open Peak77.Nominal (Turns kAt kAt_pos)
def kAxis (z : ℝ) := q*(1-z)-1
def high (z : ℝ) := Real.log z+Real.log (kAxis z)/m

variable {F x y z a b : ℝ}
theorem axis_level (ha : kAxis a=kAt F a) : high a=F := by
  rw [high,ha,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring
theorem axis_form (hu : U x y=0) : kAxis (Q x y)= -K x y := by
  have ht := decomp true x y
  change -K x y=kAxis (Q x y)-gap true*(U x y)^2 at ht
  rw [hu,zero_pow (by decide),mul_zero,sub_zero] at ht
  exact ht.symm

theorem high_tangent (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1)
    (hk : 0 < kAxis x) (hk' : 0 < kAxis y) (hs : (x-y)*(Z true-y) ≤ 0) :
    (x-y)^2/4 ≤ y*(high y-high x) := by
  have ha := strong hx hy hx' hy'
  have hb := log_line hk hk'
  have he : kAxis x-kAxis y= -q*(x-y) := by unfold kAxis;ring
  rw [he] at hb
  have ht : m*kAxis y-q*y=2790*q*(Z true-y) := by
    have hu := zeq true
    change 2790*q*Z true=2789*(q-1) at hu
    rw [Chart.m_eq,kAxis];linarith only [hu]
  have hv : (x-y)*(m*kAxis y-q*y) ≤ 0 := by
    rw [ht,show (x-y)*(2790*q*(Z true-y))=2790*q*((x-y)*(Z true-y)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [Chart.q_bounds.1]) hs
  have hp := mul_pos Chart.m_pos hk'
  apply le_of_mul_le_mul_left _ hp
  have hi := mul_le_mul_of_nonneg_left ha hp.le
  have hj := mul_le_mul_of_nonneg_left hb hy.le
  unfold high
  rw [Chart.m_eq] at hi hv ⊢
  linarith only [hi,hj,hv]

theorem axis_close (hz : 0 < z) (hz' : z ≤ 1) (hzk : 0 < kAxis z)
    (ha : 0 < a) (ha' : a ≤ 1) (he : kAxis a=kAt F a)
    (hp : F < high z) (hu : high z-F ≤ 2*drift)
    (hd : (a < Z true ∧ z ≤ Z true) ∨ (Z true < a ∧ Z true ≤ z)) :
    |z-a| ≤ dec 20000000 := by
  have hk : 0 < kAxis a := he.symm ▸ kAt_pos F a
  have h₀ := axis_level he
  have h₁ : 0 < (z-a)*(Z true-a) := by
    by_contra! hn
    have hq := high_tangent hz hz' ha ha' hzk hk hn
    rw [h₀] at hq
    exact (mul_neg_of_pos_of_neg ha (sub_neg.mpr hp)).not_ge ((by positivity : 0 ≤ (z-a)^2/4).trans hq)
  have h₂ : (a-z)*(Z true-z) ≤ 0 := by
    rcases hd with hs|hs
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (sub_pos.mp (pos_of_mul_pos_left h₁ (sub_nonneg.mpr hs.1.le))).le) (sub_nonneg.mpr hs.2)
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (sub_neg.mp (neg_of_mul_pos_left h₁ (sub_nonpos.mpr hs.1.le))).le) (sub_nonpos.mpr hs.2)
  have hq := high_tangent ha ha' hz hz' hk hzk h₂
  rw [h₀] at hq
  apply sq_clip
  have hf : 10^1*drift ≤ dec (20000000*2) := small (by decide)
  linarith only [hf,dp,hq,mul_le_mul hz' hu (sub_nonneg.mpr hp.le) (by norm_num)]

theorem turn_distance {Γ : Set Plane} {l : ChartLoop Γ} {i : Bool} (h : Route l F) (s : Face l i)
    (ht : Turns F a b) {t : ℝ} (hu : 𝒰 l t=0) :
    (R true < sign i*𝒲 l t → |𝒬 l t-a| ≤ dec 20000000) ∧
    (sign i*𝒲 l t < R true → |𝒬 l t-b| ≤ dec 20000000) := by
  let x := l.x t
  let y := l.y t
  have h₀ : U x y=0 := hu
  have hv : Spot F x y := h.point t
  have hw : 0 < sign i*𝒲 l t := hv.whalf h₀ (s t)
  have he : (sign i*𝒲 l t)^2=1-𝒬 l t := by
    rw [mul_pow,sign_sq,one_mul]
    change W x y^2=1-(1-U x y^2-W x y^2)
    rw [h₀];ring
  have hk : kAxis (𝒬 l t)= -K x y := axis_form h₀
  have hg : high (𝒬 l t)=f x y := by rw [high,hk,Real.log_neg_eq_log];rfl
  have hr := hv.reg (tiny.trans (hv.u_clear (by rw [h₀,abs_zero];positivity)).le)
  have hf : F < high (𝒬 l t) := hg.symm ▸ h.below t
  have hj : high (𝒬 l t)-F ≤ 2*drift := hg.symm ▸ (abs_le.mp hr).2
  have ha := Peak77.Whole.turns_pair ht
  have hb : b ≤ 1 := ha.2.2.1.le.trans Peak77.Whole.bounds.2.2.le
  have hs : 0 < kAxis (𝒬 l t) := hk.symm ▸ neg_pos.mpr hv.negative
  constructor
  · intro hp
    have hc : 𝒬 l t ≤ Z true := by nlinarith only [hp,hw,he,r2 true,(rb true).1]
    exact axis_close hv.posQ (Qmax _ _) hs ht.pos (ht.order.le.trans hb) ht.lo hf hj (.inl ⟨ha.1,hc⟩)
  · intro hp
    have hc : Z true ≤ 𝒬 l t := by nlinarith only [hp,hw,he,r2 true,(rb true).1]
    exact axis_close hv.posQ (Qmax _ _) hs (ht.pos.trans ht.order) hb ht.hi hf hj (.inr ⟨ha.2.1,hc⟩)
end Detect

end
end Quartic77.Upper
