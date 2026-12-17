import Quartic77.Upper.Homogeneous

/-! Bounds valid on both sides of the cut for a point and a test vector. -/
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

def Disk (x y : ℝ) := x^2+y^2 ≤ 3

theorem Disk.rot (h : Disk x y) : Disk (Fixed.Aux.U x y) (Fixed.Aux.W x y) := by
  unfold Disk; rw [rotation]; exact h

theorem Disk.swap (h : Disk x y) : Disk y x := by
  unfold Disk at *; linarith only [h]

theorem Disk.left (h : Disk x y) : |x| ≤ 2 := by
  unfold Disk at h
  rw [abs_le]; constructor <;> nlinarith only [h,sq_nonneg y]

theorem Disk.right (h : Disk x y) : |y| ≤ 2 := h.swap.left

theorem Disk.normal (h : Disk x y) : Disk (-y) x := by
  unfold Disk at *; linarith only [h]

theorem Disk.Qb (h : Disk u w) : |Fixed.Aux.Q u w| ≤ 2 := by
  unfold Disk at h
  rw [Fixed.Aux.Q,abs_le]; constructor <;> linarith only [h,sq_nonneg u,sq_nonneg w]

theorem Disk.Kb (h : Disk u w) : |Fixed.Aux.K u w| ≤ 60 :=
  ((show |(1:ℝ)| ≤ 1 by norm_num) ⊖ᵦ Cap77.Geom.pc ⊗ᵦ sq h.left
    ⊖ᵦ Cap77.Geom.qc ⊗ᵦ sq h.right).trans (by norm_num)

theorem Disk.sb (h : Disk u w) : |Fixed.Aux.shift u w| ≤ 400 :=
  (Cap77.Geom.uU ⊗ᵦ h.left ⊕ᵦ Cap77.Geom.uW ⊗ᵦ h.right).trans (by norm_num)

theorem eps_abs : |eps| ≤ 1/10^25 := by rw [abs_of_pos eps_pos]; exact eps_small.le
theorem sig_abs : |sigma| ≤ 1/10^25 := by rw [abs_of_pos sigma_pos]; exact sigma_le.trans eps_small.le
theorem nu_abs : |ν| ≤ 1/2700 := by rw [nu_real]; norm_num

theorem Disk.ksb (h : Disk u w) : |Fixed.Aux.Kstar u w| ≤ 61 :=
  (h.Kb ⊕ᵦ eps_abs ⊗ᵦ h.sb).trans (by norm_num)

theorem Disk.dQb (h : Disk u w) (g : Disk i j) : |Fixed.Aux.dQ u w i j| ≤ 16 :=
  (n2 ⊗ᵦ (h.left ⊗ᵦ g.left ⊕ᵦ h.right ⊗ᵦ g.right)).trans (by norm_num)

theorem Disk.dKb (h : Disk u w) (g : Disk i j) : |Fixed.Aux.dK u w i j| ≤ 94 := by
  have hq : |q| ≤ 105/10 := by
    rw [abs_of_pos (by linarith only [Chart.q_bounds.1])]; exact Chart.q_bounds.2.le
  exact (n2 ⊗ᵦ (Cap77.Geom.pc ⊗ᵦ h.left ⊗ᵦ g.left ⊕ᵦ hq ⊗ᵦ h.right ⊗ᵦ g.right)).trans (by norm_num)

theorem Disk.dks (h : Disk u w) (g : Disk i j) : |Fixed.Aux.dKstar u w i j| ≤ 95 :=
  (h.dKb g ⊕ᵦ eps_abs ⊗ᵦ g.sb).trans (by norm_num)

theorem powB {v r : ℝ} (h : |v| ≤ r) (n : ℕ) : |v^n| ≤ r^n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n

theorem Disk.Tb (h : Disk x y) : |Fixed.Aux.T x| ≤ 300 := by
  open Cap77.Form in
  exact (t0_size ⊕ᵦ t1_size ⊗ᵦ h.left ⊕ᵦ t3_size ⊗ᵦ powB h.left 3
    ⊕ᵦ t5_size ⊗ᵦ powB h.left 5).trans (by norm_num)

theorem Disk.bb (h : Disk x y) : |Fixed.Aux.b x| ≤ 100 := by
  have b5 : |-(Data.t5:ℝ)| ≤ 6 := by rw [abs_neg]; exact Cap77.Form.t5_size
  exact (b5 ⊗ᵦ powB h.left 4).trans (by norm_num)

theorem Disk.omega (h : Disk u w) (g : Disk i j) : |Fixed.Aux.omega u w i j| ≤ 2000 := by
  have ha0 : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
  have ha1 : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
  have ha2 : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
  have ha3 : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
  have ha4 : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
  have ha5 : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
  have hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
  have ha : |Fixed.Aux.A1 (Fixed.Aux.Q u w)| ≤ 42 := (ha0 ⊕ᵦ ha1 ⊗ᵦ h.Qb ⊕ᵦ ha2 ⊗ᵦ sq h.Qb).trans (by norm_num)
  have hb : |Fixed.Aux.A2 (Fixed.Aux.Q u w)| ≤ 42 := (ha3 ⊕ᵦ ha4 ⊗ᵦ h.Qb ⊕ᵦ ha5 ⊗ᵦ sq h.Qb).trans (by norm_num)
  have hh : |(1/2:ℝ)| ≤ 1/2 := by norm_num
  exact (ha ⊗ᵦ g.right ⊖ᵦ hb ⊗ᵦ g.left ⊖ᵦ hh ⊗ᵦ h.Qb ⊗ᵦ
    (ha2 ⊗ᵦ h.right ⊖ᵦ ha5 ⊗ᵦ h.left) ⊗ᵦ h.dQb g ⊖ᵦ hg ⊗ᵦ h.dKb g).trans (by norm_num)

theorem Disk.corr (h : Disk u w) (g : Disk i j) : |Fixed.Aux.correction u w i j| ≤ 10^8 := by
  obtain ⟨r0,r1,r2,s0,s1,s2⟩ := Data.correction_sizes
  have hr0 : |(Data.r0:ℝ)| ≤ 20000 := by exact_mod_cast r0
  have hr1 : |(Data.r1:ℝ)| ≤ 20000 := by exact_mod_cast r1
  have hr2 : |(Data.r2:ℝ)| ≤ 20000 := by exact_mod_cast r2
  have hs0 : |(Data.s0:ℝ)| ≤ 20000 := by exact_mod_cast s0
  have hs1 : |(Data.s1:ℝ)| ≤ 20000 := by exact_mod_cast s1
  have hs2 : |(Data.s2:ℝ)| ≤ 20000 := by exact_mod_cast s2
  have a := h.right ⊗ᵦ (hr0 ⊕ᵦ hr1 ⊗ᵦ h.Qb ⊕ᵦ hr2 ⊗ᵦ h.Kb) ⊗ᵦ g.left
  have b := h.left ⊗ᵦ (hs0 ⊕ᵦ hs1 ⊗ᵦ h.Qb ⊕ᵦ hs2 ⊗ᵦ h.Kb) ⊗ᵦ g.right
  exact (a ⊕ᵦ b).trans (by norm_num)

def rho (x y a b : ℝ) :=
  Fixed.Aux.omegaStar (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b) + eps*Fixed.Aux.b x*a

theorem Disk.rhob (h : Disk x y) (g : Disk a b) : |rho x y a b| ≤ 2001 :=
  (h.rot.omega g.rot ⊕ᵦ eps_abs ⊗ᵦ h.rot.corr g.rot ⊕ᵦ eps_abs ⊗ᵦ h.bb ⊗ᵦ g.left).trans (by norm_num)

end
end Quartic77.Upper
