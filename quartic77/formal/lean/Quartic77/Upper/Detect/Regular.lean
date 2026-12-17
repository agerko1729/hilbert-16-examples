import Quartic77.Upper.Detect.Base
import Quartic77.Upper.Detect.Across
import Quartic77.Upper.Detect.Kernels

/-! Comparison of the true period with the signed primitives on a regular arc. -/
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
open Full77.Touch (Duo)
open Quartic77.Fixed.Dyadic.ChordForm (H₁ H₂)
open Peak77.Nominal (kAt kAt_pos uAbs wAbs uD wD)
variable {x y F σ : ℝ}

def cZ (F σ x y : ℝ) := orient (W x y)*wD F (Q x y)-σ*uD F (Q x y)
def pullA (F σ x y a b : ℝ) := Ψ x y a b-primC x y*df₀ x y a b+
  (cZ F σ x y-raw x y)*Clear.dq x y a b

theorem affine {u a r δ s : ℝ} (hs : |s|=1) (h : s*|u|=u) (ha : |u| ≤ 2)
    (hb : |a-(|u|)| ≤ δ) (hd : δ ≤ 1) (hr : 0 ≤ r) (hu : δ ≤ r) : Duo r 1 (s*a) u := by
  have ht : |s*a-u| ≤ δ := by
    nth_rw 1 [←h]
    rw [←mul_sub,abs_mul,hs,one_mul];exact hb
  exact ⟨by linarith only [ha,hd,ht,abs_sub_abs_le_abs_sub (s*a) u],ha.trans (by norm_num),by linarith only [ht,hr,hu]⟩

theorem rad_match (h : Spot F x y) (hf : F < f x y) (hg : clip ≤ |L y|)
    (hu : |σ|=1) (hs : σ*|U x y|=U x y) :
    |cZ F σ x y - raw x y| ≤ dec 22000000 := by
  let r := dec 24000000
  let z := Q x y
  let k := kAt F z
  have rp : 0 ≤ r := (dec_pos _).le
  have rs : r ≤ 1 := (cent (by decide)).trans (by norm_num)
  have hz : |z| ≤ 1 := (abs_of_pos h.area.qp).le.trans (Qmax x y)
  have hH := boundsH hz
  have hU := affine hu hs h.disk.rot.left (roots_close h hf hg).1 rs rp le_rfl
  have hW := affine (orient_unit (W x y)) (orient_abs (W x y)) h.disk.rot.right
    (roots_close h hf hg).2 rs rp le_rfl
  have hk : dec 40000 ≤ k := kfloor h.lowerF h.area.qp (Qmax x y)
  have hj : dec 40000 ≤ -K x y := (dec_le (by decide)).trans h.area.lowerK
  have he : Duo r 2 k (-K x y) := by
    have ha : k ≤ -K x y := (h.area.k_low hf).le
    have hb : |-K x y| ≤ 10^2 := by rw [abs_neg];exact h.disk.rot.Kb.trans (by norm_num)
    refine ⟨(abs_of_pos ((dec_pos _).trans_le hk)).le.trans ((ha.trans (le_abs_self _)).trans hb),hb,?_⟩
    rw [abs_sub_comm]
    exact (k_error h hf hg).trans (le_trans (dec_le (by decide : 24000000 ≤ 49000000))
      (le_mul_of_one_le_left rp (by norm_num)))
  have hq : Duo r 0 z z := Duo.const rp (by simpa using hz)
  have ht := (hq.sq.prod he).inv (i:=40040)
    (by rw [←dec_inv];exact zden hk h.area.lowerQ) (by rw [←dec_inv];exact zden hj h.area.lowerQ)
  have hb := (((Duo.const rp hH.1).prod hW).minus ((Duo.const rp hH.2).prod hU)).prod ht
  have hm := hb.sub.trans (small (n:=22000000) (by decide))
  change |(H₁ z*(orient (W x y)*wAbs F z)-H₂ z*(σ*uAbs F z))*(z^2*k)⁻¹-
      (H₁ z*W x y-H₂ z*U x y)*(z^2*(-K x y))⁻¹| ≤ _ at hm
  dsimp only [k,z] at hm
  convert hm using 1
  congr 1
  unfold cZ raw uD wD
  ring

theorem Area.dqB (h : Area x y) (a b : ℝ) : |Clear.dq x y a b| ≤ 16*(|a|+|b|) := by
  have hu : |Clear.dq x y 1 0| ≤ 16 := h.disk.rot.dQb diskX.rot
  have hv : |Clear.dq x y 0 1| ≤ 16 := h.disk.rot.dQb diskY.rot
  rw [show Clear.dq x y a b=Clear.dq x y 1 0*a+Clear.dq x y 0 1*b by
    unfold Clear.dq Fixed.Aux.dQ Fixed.Aux.U Fixed.Aux.W;ring,mul_add]
  exact hu ⊗ᵦ le_rfl ⊕ᵦ hv ⊗ᵦ le_rfl

theorem arc_match (h : Spot F x y) (hf : F < f x y) (hg : clip ≤ |L y|)
    (hu : |σ|=1) (hs : σ*|U x y|=U x y) {a b : ℝ} (hv : Fixed.Aux.alpha x y a b=0) :
    |pullA F σ x y a b-Fixed.Aux.theta x y a b| ≤ dec 1000000*(|a|+|b|) := by
  have ht := h.matching (n:=21000000) h.area
    (h.area.pair h.disk.left h.disk.right (Clear.eps_le (by decide))
      (by rw [sub_self,abs_zero];exact (dec_pos _).le) (by rw [sub_self,abs_zero];exact (dec_pos _).le)) a b
  rw [abs_sub_comm] at ht
  have hl := (h.area.self.base h.area h.area).2.fst
  have hi := rad_match h hf hg hu hs
  have hr := ht ⊖ᵦ hl ⊗ᵦ h.dfB hg hv ⊕ᵦ hi ⊗ᵦ h.area.dqB a b
  have h₁ : 10^80000*dec 79000000 ≤ dec 21000000 := small (by decide)
  have h₂ : dec 22000000*16 ≤ dec 21000000 :=
    (show dec 22000000*16 ≤ 10^2*dec 22000000 by linarith only [dec_pos 22000000]).trans (small (by decide))
  have h₃ : 10^1*dec 21000000 ≤ dec 1000000 := small (by decide)
  have hp : dec 21000000+10^80000*dec 79000000+dec 22000000*16 ≤ dec 1000000 :=
    (add_le_add (add_le_add le_rfl h₁) h₂).trans (by linarith only [h₃,dec_pos 21000000])
  rw [pullA,show ∀ u v w z : ℝ,u-v+w-z=u-z-v+w by intros;ring]
  refine hr.trans ?_
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right hp (by positivity)
end Detect

end
end Quartic77.Upper
