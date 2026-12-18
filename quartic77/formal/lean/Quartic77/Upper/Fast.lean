import Quartic77.Upper.Quad

/-! The fast horizontal motion and regular transverse velocity near the cut. -/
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
variable {s r : ℝ}
theorem unit_abs (h : s^2 = 1) : |s| = 1 := by
  nlinarith only [h,sq_abs s,abs_nonneg s]
theorem unsign (h : s^2 = 1) (v : ℝ) : |s*v| = |v| := by rw [abs_mul,unit_abs h,one_mul]
theorem signed (h : s^2 = 1) (v : ℝ) (hv : 0 ≤ s*v) : s*v = |v| := by
  rw [←unsign h v,abs_of_nonneg hv]
theorem choose_sign (v : ℝ) : ∃ r : ℝ, r^2=1 ∧ r*v = |v| := by
  rcases le_total 0 v with h|h
  · exact ⟨1,by norm_num,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
theorem CX (x y : ℝ) : Fixed.Aux.alphaX x y = regular x y 1 0 := by
  rw [Fixed.Aux.alphaX,regular_split,zero_div,mul_zero,zero_mul,add_zero]
theorem CY (x y : ℝ) : Fixed.Aux.alphaY x y = regular x y 0 1 + eps*H x y/L y := by
  rw [Fixed.Aux.alphaY,regular_split]; change _ = _+eps*Fixed.Aux.thetaDen x y/Fixed.Aux.L y;ring
theorem slow (h : Disk x y) : |Fixed.Aux.alphaX x y| ≤ 1000 := by rw [CX];exact h.reg diskX

theorem Low.fast (hl : Low x y) (h : Disk x y) (hs : s^2=1) (hr : r^2=1)
    (hsL : 0 < s*L y) (hrK : band ≤ r*K x y) (hq : 1/1000 ≤ Q x y) :
    10^8 < s*r*Fixed.Aux.alphaY x y := by
  have hsign := signed hs _ hsL.le
  have hm : band ≤ |K x y| := by rwa [signed hr _ (band_pos.le.trans hrK)] at hrK
  have hp : s*L y < eps^2 := hsign.trans_lt (hl.pressed h hm hq)
  have hK := mul_le_mul hq hrK band_pos.le (by linarith only [hq])
  have hH : |r*(H x y-Q x y*K x y)| ≤ 1100*eps := by rw [unsign hr];exact h.H_bound
  have he : 1/10^13 ≤ r*H x y := by
    unfold band at hK
    linarith only [hK,(abs_le.mp hH).1,eps_small]
  have hl' := right_ne_zero_of_mul hsL.ne'
  have hw : (s*r*(eps*H x y/L y))*(s*L y) = eps*(r*H x y) := by
    field_simp
    rw [hs];ring
  have hr' : 10^9 < s*r*(eps*H x y/L y) := by
    apply lt_of_mul_lt_mul_right _ hsL.le
    rw [hw]
    have h₁ := mul_le_mul_of_nonneg_left he eps_pos.le
    have h₂ := mul_lt_mul_of_pos_left eps_small eps_pos
    linarith only [h₁,h₂,hp,eps_pos]
  have h₃ : |s*(r*regular x y 0 1)| ≤ 1000 := by rw [unsign hs,unsign hr];exact h.reg diskY
  rw [CY]
  linarith only [hr',(abs_le.mp h₃).1]

theorem xaway (hk : K x y ≤ 0) (hy : |L y| ≤ 1/1000) : 1/100 ≤ |x| := by
  have he : |y| ≤ 3/10 := by
    change |y+d| ≤ _ at hy
    rw [abs_le];constructor <;> linarith only [(abs_le.mp hy).1,(abs_le.mp hy).2,Chart.d_bounds.1,Chart.d_bounds.2]
  by_contra! hx
  have a₁ : |xx| ≤ 3 := by rw [abs_le];constructor <;> linarith only [xx_b.1,xx_b.2]
  have a₂ : |mixed| ≤ 4 := by rw [abs_le];constructor <;> linarith only [mixed_b.1,mixed_b.2]
  have a₃ : |yy| ≤ 10 := by rw [abs_le];constructor <;> linarith only [yy_b.1,yy_b.2]
  have ht := (hx.le ⊗ᵦ (a₁ ⊗ᵦ hx.le ⊕ᵦ a₂ ⊗ᵦ he)) ⊕ᵦ (he ⊗ᵦ (a₂ ⊗ᵦ hx.le ⊕ᵦ a₃ ⊗ᵦ he))
  rw [lin_eq] at hk
  unfold lin lon at hk
  linarith only [hk,(abs_le.mp ht).2]

theorem approx (h : Disk x y) (hi : Disk i j) :
    |regular x y i j-(K x y*dq x y i j+ν*Q x y*dk x y i j)| ≤ 10000*eps := by
  have hs : |sigma| ≤ eps := by rw [abs_of_pos sigma_pos];exact sigma_le
  have hu : |eps| ≤ eps := le_of_eq (abs_of_pos eps_pos)
  have he : regular x y i j-(K x y*dq x y i j+ν*Q x y*dk x y i j) =
      (Ks x y-K x y)*dq x y i j + ν*Q x y*(eps*Fixed.Aux.shift (Fixed.Aux.U i j) (Fixed.Aux.W i j)) -
        sigma*rho x y i j := by
    unfold regular Ks K Q dq dk Fixed.Aux.dKstar Cap77.eps
    ring
  rw [he]
  exact ((h.shift_bound ⊗ᵦ h.rot.dQb hi.rot) ⊕ᵦ (nu_abs ⊗ᵦ h.rot.Qb ⊗ᵦ (hu ⊗ᵦ hi.rot.sb))
    ⊖ᵦ hs ⊗ᵦ h.rhob hi).trans (by linarith only [eps_pos])
theorem near (h : Disk x y) (hi : Disk i j) (hk : |K x y| ≤ band) :
    |regular x y i j-ν*Q x y*dk x y i j| ≤ 1/10^7 := by
  have he : |K x y*dq x y i j| ≤ band*16 := hk ⊗ᵦ h.rot.dQb hi.rot
  have hj := approx h hi
  unfold band at he
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hj).1,(abs_le.mp hj).2,eps_small]

theorem near_X (h : Disk x y) (hk : |K x y| ≤ band) :
    |Fixed.Aux.alphaX x y + 2/2789*Q x y*lin x y| ≤ 1/10^7 := by
  have he := near h diskX hk
  rw [←CX,dk_eq,nu_real] at he
  convert he using 2
  ring
end Clear

end
end Quartic77.Upper
