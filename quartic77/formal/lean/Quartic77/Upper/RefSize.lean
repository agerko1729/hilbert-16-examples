import Quartic77.Upper.AxesRef

/-! Estimates on the reference coefficients up to the zero ellipse. -/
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

theorem h0 : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
theorem h1 : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
theorem h2 : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
theorem h3 : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
theorem h4 : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
theorem h5 : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
theorem hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
theorem hdU : |a₄+a₅*A| ≤ 12 := (h4 ⊕ᵦ h5 ⊗ᵦ hbA).trans (by norm_num)
theorem hdW : |a₁+a₂*B| ≤ 12 := (h1 ⊕ᵦ h2 ⊗ᵦ hbB).trans (by norm_num)

theorem powers (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x^n-y^n| ≤ n*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1)=x*(x^n-y^n) + (x-y)*y^n by rw [pow_succ,pow_succ];ring]
    have h := (hx ⊗ᵦ ih) ⊕ᵦ ((le_refl |x-y|) ⊗ᵦ powle hy n)
    exact h.trans_eq (by push_cast;ring)

theorem val_b (ha : |a| ≤ 6) (hb : |b| ≤ 12) (hx : |x| ≤ 1) :
    |value a b x| ≤ 20 := (powle hx 2788 ⊗ᵦ (ha ⊕ᵦ hb ⊗ᵦ hx)).trans (by norm_num)

theorem change_val (ha : |a| ≤ 6) (hb : |b| ≤ 12) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value a b x-value a b y| ≤ 100000*|x-y| := by
  have he : value a b x-value a b y = (x^2788-y^2788)*(a+b*x)+y^2788*b*(x-y) := by
    unfold value;ring
  rw [he]
  have hu := (powers hx hy 2788 ⊗ᵦ (ha ⊕ᵦ hb ⊗ᵦ hx)) ⊕ᵦ
    (powle hy 2788 ⊗ᵦ hb ⊗ᵦ (le_refl |x-y|))
  exact hu.trans (by push_cast;linarith only [abs_nonneg (x-y)])

theorem normal_b (h : Disk u w) : |normal u w| ≤ 12 := by
  have hu := (reduce bq _).trans (h5 ⊗ᵦ h.left)
  have hw := (reduce bp _).trans (h2 ⊗ᵦ h.right)
  unfold normal
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hw ⊖ᵦ hu]

theorem M_b {z : ℝ} (hz : |z| ≤ 1) (h : Disk u w) : |M z u w| ≤ 20 :=
  (powle hz 2788 ⊗ᵦ (hg ⊕ᵦ hz ⊗ᵦ normal_b h)).trans (by norm_num)
theorem dM_b {z v : ℝ} (hz : |z| ≤ 1) (hv : |v| ≤ 16) (h : Disk u w) (hu : Disk i j) :
    |dM z u w v i j| ≤ 1000000 := by
  have hm : |(2788:ℝ)| ≤ 2788 := by norm_num
  exact (hm ⊗ᵦ powle hz 2787 ⊗ᵦ hv ⊗ᵦ (hg ⊕ᵦ hz ⊗ᵦ normal_b h)
    ⊕ᵦ powle hz 2788 ⊗ᵦ (hv ⊗ᵦ normal_b h ⊕ᵦ hz ⊗ᵦ normal_b hu)).trans (by norm_num)

end Ell

end
end Quartic77.Upper
