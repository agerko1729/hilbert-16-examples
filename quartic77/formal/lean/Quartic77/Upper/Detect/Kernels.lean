import Quartic77.Upper.Detect.Route

/-! Uniform bounds for the two nominal integrands down to the annular levels. -/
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
open Peak77.Nominal (kAt kAt_pos wD uD wAbs uAbs)
open Quartic77.Fixed.Dyadic.ChordForm (H H₁ H₂ delta delta_pos)
variable {F z : ℝ}

theorem hundred {n : ℕ} (hn : 2 ≤ n) : (100:ℝ) ≤ 10^n := by
  exact (by norm_num : (100:ℝ) ≤ 10^2).trans (order hn)
theorem invscale {u : ℝ} {n : ℕ} (hn : dec n ≤ |u|) : |u⁻¹| ≤ 10^n := by
  rw [abs_inv,inv_le_comm₀ ((dec_pos _).trans_le hn) (by positivity),←one_div,←dec_inv]
  exact hn
theorem quotient {u v : ℝ} {n k : ℕ} (hu : |u| ≤ 10^n) (hv : dec k ≤ |v|) :
    |u/v| ≤ 10^(n+k) := by
  rw [pow_add,div_eq_mul_inv]
  exact hu ⊗ᵦ invscale hv
theorem mulscale {u v : ℝ} {n k : ℕ} (hu : |u| ≤ 10^n) (hv : |v| ≤ 10^k) :
    |u*v| ≤ 10^(n+k) := by rw [pow_add];exact hu ⊗ᵦ hv
theorem tot {n k : ℕ} (hn : n < k) : 2*(10:ℝ)^n ≤ 10^k := by
  exact (show 2*(10:ℝ)^n ≤ 10^(n+1) by rw [pow_succ];linarith only [pow_pos (by norm_num : (0:ℝ)<10) n]).trans (order hn)

theorem boundsH (hz : |z| ≤ 1) : |H₁ z| ≤ 10^6 ∧ |H₂ z| ≤ 10^6 := by
  have ht (a b g : ℚ) (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hg : |g| ≤ 6) :
      |H a b g z| ≤ 10^6 := by
    have hu : |(a:ℝ)| ≤ 6 := by exact_mod_cast ha
    have hv : |(b:ℝ)| ≤ 6 := by exact_mod_cast hb
    have hw : |(g:ℝ)| ≤ 6 := by exact_mod_cast hg
    have hi : |m-1| ≤ 3000 := by rw [Chart.m_eq];norm_num
    have hj : |m| ≤ 3000 := by rw [Chart.m_eq];norm_num
    have hk : |m+3/2| ≤ 3000 := by rw [Chart.m_eq];norm_num
    exact (hi ⊗ᵦ hu ⊕ᵦ hj ⊗ᵦ hv ⊗ᵦ hz ⊕ᵦ hk ⊗ᵦ hw ⊗ᵦ powB hz 2).trans (by norm_num)
  exact ⟨ht _ _ _ Data.a0_size Data.a1_size Data.a2_size,ht _ _ _ Data.a3_size Data.a4_size Data.a5_size⟩

theorem kfloor (hl : -30 < F) (hz : 0 < z) (hu : z ≤ 1) : dec 40000 ≤ kAt F z := by
  have hv : 21/10 ≤ Real.log (10:ℝ) := by
    have he := (show Low77.LogOK 10 10 1 2302 2303 1000 by decide +kernel).bounds (x:=10) (by norm_num)
    push_cast at he
    linarith only [he.1]
  rw [kAt,←Real.log_le_iff_le_exp (dec_pos 40000),dec,Real.log_pow,one_div,Real.log_inv,Chart.m_eq]
  push_cast
  linarith only [hv,hl,Real.log_nonpos hz.le hu]

theorem kceil (hr : F ≤ 0) (hz : dec 20 ≤ z) : kAt F z ≤ 10^60000 := by
  have h₁ : dec (20*2789) ≤ z^2789 := by
    rw [dec_mul];exact pow_le_pow_left₀ (dec_pos _).le hz _
  have h₂ : 0 < z := (dec_pos _).trans_le hz
  have h₃ : |Real.exp (m*F)| ≤ 10^0 := by
    rw [abs_of_pos (Real.exp_pos _),pow_zero,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le hr
  rw [kAt,mul_sub,Real.exp_sub,Peak77.Whole.exp_pow (Real.log z),Real.exp_log h₂]
  exact (le_abs_self _).trans ((quotient h₃ (h₁.trans (le_abs_self _))).trans (order (by decide)))

theorem zden {a : ℝ} (ha : dec 40000 ≤ a) (hz : dec 20 ≤ z) : dec 40040 ≤ z^2*a := by
  rw [show dec 40040=dec (20*2)*dec 40000 from dec_add (20*2) 40000,dec_mul]
  exact mul_le_mul (pow_le_pow_left₀ (dec_pos _).le hz _) ha (dec_pos _).le (sq_nonneg _)

theorem kernels (hl : -30 < F) (hr : F ≤ 0) (hz : dec 20 ≤ z) (hu : z ≤ 1) :
    |uD F z| ≤ 10^110000 ∧ |wD F z| ≤ 10^110000 := by
  have hp := (dec_pos _).trans_le hz
  have hv := kceil hr hz
  have ha := kAt_pos F z
  have hg : 1 ≤ delta := gp.1
  have bd (x : ℝ) (hx : x ≤ 2*(10:ℝ)^60000) : |Real.sqrt (x/delta)| ≤ 10^60001 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
    have hi := hundred (by decide : 2 ≤ 60001)
    refine ⟨by positivity,(div_le_iff₀ delta_pos).mpr ?_⟩
    refine (hx.trans (tot (by decide : 60000 < 60001))).trans ?_
    exact (le_self_pow₀ (le_trans (by norm_num) hi) (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) hg)
  have big := hundred (by decide : 2 ≤ 60000)
  have hU : |uAbs F z| ≤ 10^60001 := by
    apply bd
    have h' : q*(1-z) ≤ q := mul_le_of_le_one_right (by linarith only [Chart.q_bounds.1]) (by linarith)
    change q*(1-z)-1-kAt F z ≤ _
    generalize (10:ℝ)^60000 = B at big hv ⊢
    linarith only [h',big,ha,Chart.q_bounds.2]
  have hW : |wAbs F z| ≤ 10^60001 := by
    apply bd
    have h' : p*z ≤ p := mul_le_of_le_one_right (by linarith only [Chart.p_bounds.1]) hu
    change 1-p+p*z+kAt F z ≤ _
    generalize (10:ℝ)^60000 = B at big hv ⊢
    linarith only [h',big,hv]
  have hH := boundsH ((abs_of_pos hp).le.trans hu)
  have hD := (zden (kfloor hl hp hu) hz).trans (le_abs_self _)
  exact ⟨(quotient (mulscale hH.2 hU) hD).trans (order (by decide)),
    (quotient (mulscale hH.1 hW) hD).trans (order (by decide))⟩
end Detect

end
end Quartic77.Upper
