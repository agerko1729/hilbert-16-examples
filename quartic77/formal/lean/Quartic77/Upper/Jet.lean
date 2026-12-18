import Quartic77.Upper.Primitive
import Quartic77.Upper.RefSize

/-! Quantitative comparison with the extended primitive. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Ell
open Clear
open EllipseRef77 (zu zw A)
open Set MeasureTheory
local notation "a₀" => (Data.a0:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₂" => (Data.a2:ℝ)
local notation "a₃" => (Data.a3:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)

theorem grad_size (h : Disk x y) (hg : Disk a b) (ht : |K x y| ≤ 1/10000) :
    |grad x y a b| ≤ 10^8 := by
  obtain ⟨hz,hu,hv⟩ := axes ht
  have hh : |(2788:ℝ)| ≤ 2788 := by norm_num
  have hv' : |dq x y a b| ≤ 16 := h.rot.dQb hg.rot
  have ha := val_b h0 hdW hv ⊗ᵦ hg.rot.right ⊖ᵦ val_b h3 hdU hu ⊗ᵦ hg.rot.left
  have hb := (h.rot.dKb hg.rot ⊗ᵦ M_b hz h.rot) ⊕ᵦ ht ⊗ᵦ dM_b hz hv' h.rot hg.rot
  have hd := nu_abs ⊗ᵦ (hh ⊗ᵦ powle hz 2787 ⊗ᵦ hv' ⊗ᵦ h.Tb ⊕ᵦ powle hz 2788 ⊗ᵦ (h.tpb ⊗ᵦ hg.left))
  exact ((ha ⊖ᵦ hb) ⊖ᵦ hd).trans (by norm_num)

theorem grad_error (h : Disk x y) (hg : Disk a b) (ht : |K x y| ≤ 1/10000) :
    |bare x y a b-grad x y a b| ≤ 10^7*|K x y| := by
  obtain ⟨hz,hu,hv⟩ := axes ht
  have hu' : |Q x y - zu (U x y)| ≤ |K x y| := by
    have he : Q x y = zu (U x y)+K x y/q := Qu _ _
    rw [he,add_sub_cancel_left];exact reduce bq _
  have hv' : |Q x y - zw (V x y)| ≤ |K x y| := by
    have he : Q x y = zw (V x y)+K x y/p := Qw _ _
    rw [he,add_sub_cancel_left];exact reduce bp _
  have h₁ := (change_val h0 hdW hz hv).trans (mul_le_mul_of_nonneg_left hv' (by norm_num))
  have h₂ := (change_val h3 hdU hz hu).trans (mul_le_mul_of_nonneg_left hu' (by norm_num))
  have h₃ := ((reduce bp _).trans (h2 ⊗ᵦ hg.rot.right)) ⊖ᵦ ((reduce bq _).trans (h5 ⊗ᵦ hg.rot.left))
  have hd : |dq x y a b| ≤ 16 := h.rot.dQb hg.rot
  rw [grad_eq]
  exact ((h₁ ⊗ᵦ hg.rot.right ⊖ᵦ h₂ ⊗ᵦ hg.rot.left) ⊕ᵦ (le_refl |K x y|) ⊗ᵦ
    (powle hz 2788 ⊗ᵦ hz ⊗ᵦ h₃ ⊕ᵦ dM_b hz hd h.rot hg.rot)).trans (by linarith only [abs_nonneg (K x y)])

theorem bare_error (h : Disk x y) (hg : Disk a b) (ht : |K x y| ≤ 1/10000) (he : cut ≤ |L y|) :
    |err x y a b - bare x y a b| ≤ 10^20*eps := by
  have hp := (axes ht).1
  have hz := gapQ (show -1/10000 ≤ K x y by linarith only [(abs_le.mp ht).1])
  have hn := Wclose h (cut_reg.trans he)
  have hd : |Q x y^2787 * rem x y a b - bare x y a b| ≤ 10^9*eps := by
    rw [bare_eq]
    exact (powle hp 2788 ⊗ᵦ (abs_of_pos eps_pos).le ⊗ᵦ
      (h.rot.corr hg.rot ⊕ᵦ h.bb ⊗ᵦ hg.left)).trans (by linarith only [eps_pos])
  have hu : err x y a b - bare x y a b = (W y-1)*Q x y^2787*rem x y a b +
      (Q x y^2787 * rem x y a b - bare x y a b) := by
    rw [err,z,max_eq_left (by linarith only [hz])];ring
  rw [hu]
  exact (hn ⊗ᵦ powle hp 2787 ⊗ᵦ h.remb hg ⊕ᵦ hd).trans (by linarith only [eps_pos])

theorem compare (h : Disk x y) (ht : |K x y| ≤ cut) (he : cut ≤ |L y|) (a b : ℝ) :
    |err x y a b - grad x y a b| ≤ 10^8*cut*(|a|+|b|) := by
  have hk : |K x y| ≤ 1/10000 := ht.trans (by linarith only [cut_le])
  let f := fun a b => err x y a b - grad x y a b
  have eq : f a b = a*f 1 0+b*f 0 1 := by
    unfold f err
    rw [rem_linear x y a b,grad_linear x y a b]
    ring
  apply extend_bound eq
  intro i j h'
  have ha := bare_error h h' hk he
  have hb := grad_error h h' hk
  unfold f
  linarith only [abs_sub_le (err x y i j) (bare x y i j) (grad x y i j),ha,hb,ht,ecmp,cmp,gpos,cut_pos]

end Ell

end
end Quartic77.Upper
