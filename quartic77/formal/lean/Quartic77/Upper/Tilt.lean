import Quartic77.Upper.Endpoint

/-! Strict angular motion in the regular part of the ellipse band. -/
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

namespace Clear
theorem Hb (h : Disk x y) : |H x y| ≤ 200 := by
  have hu : |Q x y*K x y| ≤ 2*60 := h.rot.Qb ⊗ᵦ h.rot.Kb
  linarith only [abs_sub_abs_le_abs_sub (H x y) (Q x y*K x y),
    show |H x y-Q x y*K x y| ≤ 1100*eps from h.H_bound,hu,eps_small]

theorem turning (h : Disk x y) (he : cut ≤ |L y|) (hk : |K x y| ≤ band) :
    x*Fixed.Aux.alphaX x y+y*Fixed.Aux.alphaY x y < 0 := by
  have ha : |eps/L y| ≤ 1/10^15 := by
    rw [abs_div,abs_of_pos eps_pos,div_le_iff₀ (cut_pos.trans_le he)]
    linarith only [ecmp,cmp,gpos,he]
  have hb := (ha ⊗ᵦ h.right) ⊗ᵦ Hb h
  have hc := near h h hk
  rw [nu_real,dk_eq] at hc
  have hq := bandQ hk
  have hd : 1/2 ≤ lin x y*x+lon x y*y := by
    have hh := (abs_le.mp hk).2
    unfold band at hh
    linarith only [hh,lin_eq x y]
  rw [←Fixed.Aux.alpha_linear x y x y, regular_split]
  change regular x y x y + eps*(y/L y)*H x y < 0
  have hm := mul_le_mul hq hd (by norm_num) (by linarith only [hq])
  rw [show eps*(y/L y)*H x y=eps/L y*y*H x y by ring]
  linarith only [hm,(abs_le.mp hb).2,(abs_le.mp hc).2]
end Clear

end
end Quartic77.Upper
