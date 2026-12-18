import Quartic77.Upper.Detect.Polys

/-! Coefficient comparison on safe subregions of the exterior. -/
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

open Full77.Touch (Duo)
open Cap77.Geom (prod plus)
open Tau (P nx ny den)
variable {F x y a b δ : ℝ}
theorem dec_inv (n : ℕ) : dec n=1/10^n := one_div_pow _ _
theorem order {n k : ℕ} (h : n ≤ k) : (10:ℝ)^n ≤ 10^k :=
  pow_le_pow_right₀ (by norm_num) h

structure Area (x y : ℝ) : Prop where
  disk : Disk x y
  lowerQ : dec 20 ≤ Q x y
  lowerK : dec 37000 ≤ -K x y
theorem Spot.area (h : Spot F x y) : Area x y :=
  ⟨h.disk,(dec_le (by decide)).trans h.lowerQ.le,
    (dec_le (by decide)).trans ((h.lowerK.le).trans_eq (abs_of_neg h.negative))⟩

namespace Area
variable (h : Area x y)
include h
theorem qp : 0 < Q x y := (dec_pos 20).trans_le h.lowerQ
theorem kn : K x y < 0 := neg_pos.mp ((dec_pos 37000).trans_le h.lowerK)
theorem base : Q x y*K x y ≤ -dec 37020 := by
  have he := mul_le_mul h.lowerQ h.lowerK (dec_pos _).le h.qp.le
  rw [←dec_add,mul_neg] at he
  exact le_neg.mpr he

theorem pair (hb : |a| ≤ 2) (hc : |b| ≤ 2)
    (he : eps ≤ δ) (hx : |x-a| ≤ δ) (hy : |y-b| ≤ δ) : Pair δ x y a b := by
  have h₁ : (2:ℝ) ≤ 10^1 := by norm_num
  have h₂ : δ ≤ 10^1*δ := le_mul_of_one_le_left (eps_pos.le.trans he) (by norm_num)
  exact ⟨he,⟨h.disk.left.trans h₁,hb.trans h₁,hx.trans h₂⟩,
    ⟨h.disk.right.trans h₁,hc.trans h₁,hy.trans h₂⟩⟩

theorem self : Pair eps x y x y :=
  h.pair h.disk.left h.disk.right le_rfl (by simp [eps_pos.le]) (by simp [eps_pos.le])
omit h in
theorem den0 : den.val false x y=(Q x y*K x y)^2 := by
  simp only [Tau.den_eq,Tau.bottom,Tau.prod,Tau.step,Tau.sig,Bool.false_eq_true,if_false,
    zero_mul,sub_zero,add_zero,pow_two]
theorem denB (j : Bool) : dec 75000 ≤ den.val j x y := by
  have hu : dec 74040 ≤ den.val false x y := by
    rw [den0,←neg_sq,show dec 74040=(dec 37020)^2 from dec_mul 37020 2]
    exact pow_le_pow_left₀ (dec_pos _).le (le_neg.mp h.base) _
  have hv := h.self.bound den Pair.keys.2.2.2.1 j false
  have ht : |den.val j x y-den.val false x y| ≤ dec 75000 := hv.sub.trans (esmall _ _ (by decide))
  linarith only [hu,(abs_le.mp ht).1,two_dec (by decide : 74040+1 ≤ 75000)]

theorem hneg : Clear.H x y ≤ -dec 38000 := by
  have ha := h.disk.H_bound
  change |Clear.H x y-Q x y*K x y| ≤ 1100*eps at ha
  linarith only [h.base,(abs_le.mp ha).2,two_dec (by decide : 37020+1 ≤ 38000),eps_pos,
    esmall 38000 4 (by decide)]
end Area
namespace Pair
variable (h : Pair δ x y a b)
include h
theorem qk : Duo δ 250 (Q x y) (Q a b) ∧ Duo δ 250 (K x y) (K a b) := by
  have hu := h.bound Tau.Q keys.1 false false
  have hv := h.bound Tau.K keys.2.1 false false
  rw [Tau.Q_eq,Tau.Q_eq] at hu
  rw [Tau.K_eq,Tau.K_eq] at hv
  exact ⟨hu,hv⟩

theorem comp (ha : Area x y) (hb : Area a b) {n : Tau.Term} (hn : ok n) (j k : Bool) :
    Duo δ 160000 (P n j x y) (P n k a b) := by
  have hu := (h.bound den keys.2.2.2.1 j k).inv (i:=75000)
    (by rw [←dec_inv];exact ha.denB j) (by rw [←dec_inv];exact hb.denB k)
  simp only [P,div_eq_mul_inv]
  exact ((h.bound n hn j k).prod hu).grow (by decide)
end Pair

namespace Spot
variable (h : Spot F x y)
include h
theorem wallpair (hg : |L y| ≤ clip) : Pair clip x y x (-d) := by
  refine h.area.pair h.disk.left ?_ (Clear.eps_le (by decide)) (by simp [cp.le]) ?_
  · rw [abs_neg,abs_le];constructor <;> linarith only [Full77.d_bounds.1,Full77.d_bounds.2]
  · rw [sub_neg_eq_add];exact hg

theorem wall (hg : |L y| ≤ clip) : Area x (-d) := by
  have hh := (h.wallpair hg).qk
  have hv : (10:ℝ)^250*clip ≤ dec 37000 := small (by decide)
  have hu := (abs_le.mp (hh.1.sub.trans hv)).2
  have hw := (abs_le.mp (hh.2.sub.trans hv)).1
  have hq : dec 20 ≤ Q x (-d) := by
    have hm : dec 13 < Q x y := h.lowerQ
    linarith only [hm,hu,dec_le (by decide : 20 ≤ 37000),two_dec (by decide : 13+1 ≤ 20)]
  have hk : dec 36002 ≤ -K x y := h.lowerK.le.trans_eq (abs_of_neg h.negative)
  refine ⟨?_,hq,by linarith only [hk,hw,two_dec (by decide : 36002+1 ≤ 37000)]⟩
  rw [show Q x (-d) = 1-x^2-(-d)^2 from Chart.Q_formula _ _] at hq
  unfold Disk
  linarith only [hq,dec_pos 20]
end Spot
end Detect

end
end Quartic77.Upper
