import Quartic77.Upper.Clearing

/-! Pointwise bounds for the weighted energy and its derivative before clearance. -/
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

open Clear

theorem diskX : Disk 1 0 := by norm_num [Disk]
theorem diskY : Disk 0 1 := diskX.swap

theorem Disk.tpb (h : Disk x y) : |tp x| ≤ 600 := by
  open Cap77.Form in
  have h₁ : |(3:ℝ)| ≤ 3 := by norm_num
  have h₂ : |(5:ℝ)| ≤ 5 := by norm_num
  exact (t1_size ⊕ᵦ t3_size ⊗ᵦ h₁ ⊗ᵦ powB h.left 2 ⊕ᵦ
    t5_size ⊗ᵦ h₂ ⊗ᵦ powB h.left 4).trans (by norm_num)

theorem Disk.reg (h : Disk x y) (g : Disk a b) : |regular x y a b| ≤ 1000 :=
  ((h.rot.ksb ⊗ᵦ h.rot.dQb g.rot) ⊕ᵦ (nu_abs ⊗ᵦ h.rot.Qb ⊗ᵦ h.rot.dks g.rot)
    ⊖ᵦ sig_abs ⊗ᵦ h.rhob g).trans (by norm_num)

theorem Disk.remb (h : Disk x y) (g : Disk a b) : |rem x y a b| ≤ 10000 := by
  have hn : |1-ν| ≤ 1 := by rw [nu_real];norm_num
  exact (h.rot.Qb ⊗ᵦ (h.rhob g ⊖ᵦ nu_abs ⊗ᵦ h.tpb ⊗ᵦ g.left) ⊖ᵦ
    hn ⊗ᵦ h.Tb ⊗ᵦ h.rot.dQb g.rot).trans (by norm_num)

theorem Wpos (y : ℝ) : 0 < W y := Real.exp_pos _
theorem Disk.Lsmall (h : Disk x y) : |L y| ≤ 3 := by
  change |y+d| ≤ 3
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h.right).1,(abs_le.mp h.right).2,Chart.d_bounds.1,Chart.d_bounds.2]
theorem Disk.Wsmall (h : Disk x y) (hl : L y ≠ 0) : W y ≤ 3 := by
  have he := Real.log_le_sub_one_of_pos (abs_pos.mpr hl)
  rw [Real.log_abs] at he
  have h' : Real.log (L y) ≤ 2 := by linarith only [he,h.Lsmall]
  have hm := mul_le_mul_of_nonneg_left h' eps_pos.le
  have hw : 2789*eps*Real.log (L y) ≤ 1/2 := by linarith only [hm,eps_small]
  have hh := Real.add_one_le_exp (-(2789*eps*Real.log (L y)))
  rw [Real.exp_neg,←one_div] at hh
  have h₂ : 1/2 ≤ 1/W y := by unfold W; linarith only [hw,hh]
  linarith only [(le_div_iff₀ (Wpos y)).mp h₂]
theorem Qle (x y : ℝ) : Q x y ≤ 1 := by
  unfold Q;rw [Chart.Q_formula]; linarith only [sq_nonneg x,sq_nonneg y]
theorem zle (x y : ℝ) : z x y ≤ 1 := max_le (Qle x y) zero_le_one
theorem znn (x y : ℝ) : 0 ≤ z x y := le_max_right _ _
theorem powle {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) : |t^n| ≤ 1 := by simpa only [one_pow] using powB ht n

theorem rho_linear (x y a b : ℝ) : rho x y a b = a*rho x y 1 0+b*rho x y 0 1 := by
  unfold rho
  generalize Fixed.Aux.U x y = u, Fixed.Aux.W x y = w
  simp only [Fixed.Aux.U,Fixed.Aux.W,Fixed.Aux.omegaStar,Fixed.Aux.omega,Fixed.Aux.dQ,Fixed.Aux.dK,Fixed.Aux.correction]
  ring
theorem dq_eq (x y a b : ℝ) : dq x y a b = -2*(x*a+y*b) := by
  unfold dq Fixed.Aux.dQ;rw [dot]
theorem rem_linear (x y a b : ℝ) : rem x y a b = a*rem x y 1 0+b*rem x y 0 1 := by
  unfold rem
  rw [rho_linear x y a b]
  simp only [dq_eq];ring

theorem extend_bound {f : ℝ → ℝ → ℝ} {r : ℝ}
    (eq : f a b = a*f 1 0 + b*f 0 1) (h : ∀ {i j : ℝ}, Disk i j → |f i j| ≤ r) :
    |f a b| ≤ r*(|a|+|b|) := by
  rw [eq]
  exact ((le_rfl ⊗ᵦ h diskX) ⊕ᵦ (le_rfl ⊗ᵦ h diskY)).trans_eq (by ring)

theorem Disk.errb (h : Disk x y) (a b : ℝ) :
    |err x y a b| ≤ W y * z x y^2787 * 10000 * (|a|+|b|) := by
  have hz := mul_nonneg (Wpos y).le (pow_nonneg (znn x y) 2787)
  rw [err,abs_mul,abs_of_nonneg hz,mul_assoc (W y*z x y^2787)]
  exact mul_le_mul_of_nonneg_left (extend_bound (rem_linear x y a b) h.remb) hz

theorem Disk.Wz (h : Disk x y) (hl : L y ≠ 0) (n : ℕ) : W y*z x y^n ≤ 3 := by
  have hz : z x y^n ≤ 1 := pow_le_one₀ (znn _ _) (zle _ _)
  exact (mul_le_of_le_one_right (Wpos y).le hz).trans (h.Wsmall hl)

theorem Disk.Jb (h : Disk x y) (hl : L y ≠ 0) :
    |J x y-W y*z x y^2789*K x y| ≤ 3300*eps := by
  have he : z x y^2789 = z x y^2788*Q x y := by
    unfold z
    rcases le_total (Q x y) 0 with hx|hx
    · simp [max_eq_right hx]
    · rw [max_eq_left hx]; exact pow_succ _ _
  have hu : |W y*z x y^2788| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg (Wpos y).le (pow_nonneg (znn _ _) _))]
    exact h.Wz hl _
  have hd : J x y-W y*z x y^2789*K x y = W y*z x y^2788*(H x y-Q x y*K x y) := by
    rw [he,J];ring
  rw [hd]
  exact (hu ⊗ᵦ h.H_bound).trans_eq (by ring)

end
end Quartic77.Upper
