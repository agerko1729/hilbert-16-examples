import Quartic77.Upper.Detect.LogStrong
import Quartic77.Upper.Detect.Closed

/-! A narrow tube at either axis would localize the entire periodic orbit. -/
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

open Cap77.Geom (prod plus)
variable {x y F : ℝ} {Γ : Set Plane} {l : ChartLoop Γ}

theorem coords (x y : ℝ) : x = c*U x y+e*W x y ∧ y = -e*U x y+c*W x y := by
  change x=c*(c*x-e*y)+e*(e*x+c*y) ∧ y= -e*(c*x-e*y)+c*(e*x+c*y)
  constructor
  · linear_combination -x*Chart.unit_rotation
  · linear_combination -y*Chart.unit_rotation

theorem long_bound (j : Bool) (hu : |transverse j x y| ≤ 1/10^35) (hq : |Q x y-Z j| ≤ 1/10^35) :
    |(|longitudinal j x y|-R j)| ≤ 1/10^32 := by
  let a := |longitudinal j x y|
  have he : a^2-R j^2=Z j-Q x y-(transverse j x y)^2 := by
    rw [shape j x y,r2,show a^2=(longitudinal j x y)^2 from sq_abs _];ring
  have hh : |a^2-R j^2| ≤ 2/10^35 := by
    have hg := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hg
    rw [he,abs_le]
    constructor <;> linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2,hg,sq_nonneg (transverse j x y)]
  have hj : 1/5 ≤ a+R j := by
    have ha : 0 ≤ a := abs_nonneg _
    linarith only [ha,(rb j).1]
  rw [show a^2-R j^2=(a-R j)*(a+R j) by ring,abs_mul,abs_of_pos (by linarith only [hj] : 0<a+R j)] at hh
  change |a-R j| ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left hj (abs_nonneg (a-R j))]

theorem signs {w : ℝ → ℝ} (hc : Continuous w) (hn : ∀ t, w t ≠ 0) :
    ∃ j : Bool, ∀ t, 0 < sign j*w t := by
  by_cases h : ∀ t, 0 < w t
  · exact ⟨true,fun t => by simpa [sign] using h t⟩
  push Not at h
  obtain ⟨u,hu⟩ := h
  refine ⟨false,fun t => ?_⟩
  change 0 < -1*w t
  rw [neg_one_mul,neg_pos]
  by_contra! ht
  obtain ⟨v,hv⟩ := intermediate_value_univ u t hc ⟨hu,ht⟩
  exact hn v hv

theorem signed_err {v a b : ℝ} {i : Bool} (hv : 0 < sign i*v) (hr : |(|v|-a)| ≤ b) :
    |v-sign i*a| ≤ b := by
  cases i <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hv ⊢
  · rw [abs_of_neg (neg_pos.mp hv),show -v-a= -(v- -a) by ring,abs_neg] at hr
    exact hr
  · rwa [abs_of_pos hv] at hr

theorem to_axis (j b : Bool) (hu : |transverse j x y| ≤ 1/10^35)
    (hw : |longitudinal j x y-sign b*R j| ≤ 1/10^32) :
    |x-sign b*X₀ j| ≤ 1/10^31 ∧ |y-sign b*Y₀ j| ≤ 1/10^31 := by
  have lin {a b' z u w r : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ 1)
      (he : z=a*u+b'*w) (h₁ : |u| ≤ 1/10^35) (h₂ : |w-sign b*r| ≤ 1/10^32) :
      |z-sign b*(b'*r)| ≤ 1/10^31 := by
    rw [he,show a*u+b'*w-sign b*(b'*r)=a*u+b'*(w-sign b*r) by ring]
    exact (plus (prod ha h₁) (prod hb h₂)).trans (by norm_num)
  have hc : |c| ≤ 1 := by exact_mod_cast Data.c_size
  have he : |e| ≤ 1 := by exact_mod_cast Data.e_size
  have he' : |-e| ≤ 1 := by rwa [abs_neg]
  have ha := coords x y
  cases j
  · exact ⟨lin he hc (ha.1.trans (add_comm _ _)) hu hw,lin hc he' (ha.2.trans (add_comm _ _)) hu hw⟩
  · exact ⟨lin hc he ha.1 hu hw,lin he' hc ha.2 hu hw⟩

theorem long_cont (j : Bool) (l : ChartLoop Γ) :
    Continuous (fun t => longitudinal j (l.x t) (l.y t)) := by
  have hx : Continuous l.x := l.toLoop.continuous.fst
  have hy : Continuous l.y := l.toLoop.continuous.snd
  cases j
  · exact (continuous_const.mul hx).sub (continuous_const.mul hy)
  · exact (continuous_const.mul hx).add (continuous_const.mul hy)

theorem Track.no_axis (h : Track l F) (j : Bool)
    (ht : ∀ t, |transverse j (l.x t) (l.y t)| ≤ 1/10^35)
    (hz : ∀ t, |Q (l.x t) (l.y t)-Z j| ≤ 1/10^35) : False := by
  have ha (t : ℝ) := long_bound j (ht t) (hz t)
  have hn (t : ℝ) : longitudinal j (l.x t) (l.y t) ≠ 0 := by
    intro hf
    have hv := (abs_le.mp (ha t)).1
    rw [hf,abs_zero] at hv
    linarith only [hv,(rb j).1]
  obtain ⟨b,hb⟩ := signs (long_cont j l) hn
  have hv (t : ℝ) := to_axis j b (ht t) (signed_err (hb t) (ha t))
  have ok {u v w : ℝ} (hu : |u-v| ≤ 1/10^31) (hv : |v-w| ≤ 1/10^22) :
      |u-w| < Place.radius :=
    (abs_sub_le _ _ _).trans_lt ((add_le_add hu hv).trans_lt (by norm_num [Place.radius,dec]))
  exact (axis j b).excludes l h.periodic (fun t => ok (hv t).1 (locate j b).1)
    (fun t => (ok (hv t).2 (locate j b).2).le)
end Detect

end
end Quartic77.Upper
