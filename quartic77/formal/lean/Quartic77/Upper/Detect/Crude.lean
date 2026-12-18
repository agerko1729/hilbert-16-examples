import Quartic77.Upper.Detect.WallGap
import Quartic77.Upper.Detect.Regular

/-! Coarse comparison where the two wall crossings almost coincide. -/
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
variable {x y F : ℝ}
theorem addsc {a b : ℝ} {i j n : ℕ} (ha : |a| ≤ 10^i) (hb : |b| ≤ 10^j)
    (hn : max i j < n) : |a+b| ≤ 10^n := by
  refine (ha ⊕ᵦ hb).trans ?_
  refine (add_le_add (order (le_max_left i j)) (order (le_max_right i j))).trans ?_
  rw [←two_mul];exact tot hn

theorem subsc {a b : ℝ} {i j n : ℕ} (ha : |a| ≤ 10^i) (hb : |b| ≤ 10^j)
    (hn : max i j < n) : |a-b| ≤ 10^n := by
  rw [sub_eq_add_neg]
  exact addsc ha (by rwa [abs_neg]) hn
theorem Area.dfb (h : Area x y) (a b : ℝ) : |df₀ x y a b| ≤ 10^38000*(|a|+|b|) := by
  have ha (i j : ℝ) (ht : Disk i j) : |clean x y i j| ≤ 10^4 :=
    (h.disk.rot.Kb ⊗ᵦ h.disk.rot.dQb ht.rot ⊕ᵦ nu_abs ⊗ᵦ h.disk.rot.Qb ⊗ᵦ h.disk.rot.dKb ht.rot).trans
      (by norm_num)
  have he : clean x y a b = clean x y 1 0*a + clean x y 0 1*b := by
    rw [first₀,second₀,Detect.split];unfold U W Fixed.Aux.U Fixed.Aux.W;ring
  have hn : dec 37020 ≤ |Q x y*K x y| := (le_neg.mp h.base).trans (neg_le_abs _)
  have hb := h.split a b
  have hk : df₀ x y a b = clean x y a b/(Q x y*K x y) :=
    (eq_div_iff (mul_ne_zero h.qp.ne' h.kn.ne)).mpr ((mul_comm _ _).trans hb)
  rw [hk,he,add_div,mul_add,mul_div_right_comm,mul_div_right_comm (clean x y 0 1)]
  have hd := order (by decide : 4+37020 ≤ 38000)
  exact (quotient (ha _ _ diskX) hn).trans hd ⊗ᵦ le_rfl ⊕ᵦ (quotient (ha _ _ diskY) hn).trans hd ⊗ᵦ le_rfl

theorem Area.rawB (h : Area x y) : |raw x y| ≤ 10^50000 := by
  have hg := boundsH ((abs_of_pos h.qp).le.trans (Qmax x y))
  have ht : (2:ℝ) ≤ 10^1 := by norm_num
  have hi := mulscale hg.1 (h.disk.rot.right.trans ht)
  have hj := mulscale hg.2 (h.disk.rot.left.trans ht)
  have hd := zden ((dec_le (by decide : 37000 ≤ 40000)).trans h.lowerK) h.lowerQ
  exact (quotient (subsc (n:=10) hi hj (by decide)) (hd.trans (le_abs_self _))).trans (order (by decide))

theorem Spot.residual (h : Spot F x y) {σ : ℝ} (hu : |σ|=1) (a b : ℝ) :
    |pullA F σ x y a b-Fixed.Aux.theta x y a b| ≤ 10^200000*(|a|+|b|) := by
  let r := |a|+|b|
  have hr : 0 ≤ r := by unfold r;positivity
  have hd := kernels h.lowerF h.upperF h.area.lowerQ (Qmax x y)
  have hw : |cZ F σ x y| ≤ 10^120000 := by
    unfold cZ
    have hb (u v : ℝ) (hs : |u|=1) (hv : |v| ≤ 10^110000) : |u*v| ≤ 10^110000 :=
      (by rwa [abs_mul,hs,one_mul])
    exact subsc (hb _ _ (orient_unit _) hd.2) (hb _ _ hu hd.1) (by decide)
  have hi : |Ψ x y a b| ≤ 10^160000*r := by
    unfold r
    rw [←h.area.pull,mul_add]
    exact h.area.nxB ⊗ᵦ le_rfl ⊕ᵦ h.area.nyB ⊗ᵦ le_rfl
  have he (n k : ℕ) (hm : n+k ≤ 160000) : (10:ℝ)^n*(10^k*r) ≤ 10^160000*r := by
    rw [←mul_assoc,←pow_add];exact mul_le_mul_of_nonneg_right (order hm) hr
  have hf : |primC x y*df₀ x y a b| ≤ 10^160000*r :=
    ((h.area.self.base h.area h.area).2.fst ⊗ᵦ h.area.dfb a b).trans (he _ _ (by decide))
  have hk : |Clear.dq x y a b| ≤ 10^2*r :=
    (h.area.dqB a b).trans (mul_le_mul_of_nonneg_right (by norm_num) hr)
  have hg : |(cZ F σ x y-Detect.raw x y)*Clear.dq x y a b| ≤ 10^160000*r :=
    (subsc (n:=130000) hw h.area.rawB (by decide) ⊗ᵦ hk).trans (he _ _ (by decide))
  have hp := hi ⊖ᵦ hf ⊕ᵦ hg ⊖ᵦ h.actual a b
  refine hp.trans ?_
  have hq : 4*(10:ℝ)^160000 ≤ 10^200000 := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (tot (by decide : 160000 < 180000)) (by norm_num)).trans (tot (by decide))
  change 10^160000*r+10^160000*r+10^160000*r+10^160000*r ≤ 10^200000*r
  rw [show ∀ u v : ℝ,u*v+u*v+u*v+u*v=(4*u)*v by intros;ring]
  exact mul_le_mul_of_nonneg_right hq hr
end Detect

end
end Quartic77.Upper
