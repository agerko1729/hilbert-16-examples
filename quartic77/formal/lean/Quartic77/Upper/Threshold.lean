import Quartic77.Upper.ClearSize

/-! Peeling off powers of ten without evaluating the exponent in the perturbation. -/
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
def dec (n : ℕ) : ℝ := (1/10)^n
theorem dec_pos (n : ℕ) : 0 < dec n := pow_pos (by norm_num) _
theorem dec_le {n m : ℕ} (h : n ≤ m) : dec m ≤ dec n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem dec_add (n m : ℕ) : dec (n+m) = dec n*dec m := pow_add _ _ _
theorem dec_mul (n m : ℕ) : dec (n*m) = (dec n)^m := pow_mul _ _ _
theorem small {n m k : ℕ} (h : n+k ≤ m) : (10:ℝ)^k*dec m ≤ dec n := by
  have he := dec_le h
  rw [dec_add n k,show dec k = 1/(10:ℝ)^k by simp only [dec,one_div_pow],mul_one_div] at he
  exact (le_div_iff₀' (pow_pos (by norm_num) _)).mp he
theorem eps_le {n : ℕ} (h : n ≤ 125000000) : eps ≤ dec n :=
  Cap77.eps_power.le.trans (dec_le h)
theorem esmall (n k : ℕ) (h : n+k ≤ 125000000) : (10:ℝ)^k * eps ≤ dec n := by
  rw [Cap77.eps_power]
  exact small h
theorem logdec (n : ℕ) : -10*n ≤ Real.log (dec n) := by
  have h : Real.log (10:ℝ) ≤ 10 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  rw [dec,Real.log_pow,one_div,Real.log_inv]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr h)]

def g := dec 36000
def cut := dec 30300
def band : ℝ := 1/10^9
theorem gpos : 0 < g := dec_pos _
theorem cut_pos : 0 < cut := dec_pos _
theorem band_pos : 0 < band := by norm_num [band]
theorem cut_le : cut ≤ 1/10^20 := by
  exact (dec_le (n:=20) (m:=30300) (by decide)).trans (by norm_num [dec])
theorem cmp : 10^20*g ≤ cut := small (n:=30300) (m:=36000) (by decide)
theorem ecmp : 10^20*eps ≤ g := esmall _ _ (by decide)
theorem ecle : eps ≤ cut := eps_le (by decide)
theorem cut_reg : eps^2 ≤ cut :=
  (show eps^2 ≤ eps by nlinarith only [eps_pos,eps_small]).trans ecle

def mass (x y : ℝ) := W y*z x y^2789*|K x y|
def Low (x y : ℝ) := mass x y ≤ g

theorem log_eps2 : -2500000000 ≤ Real.log (eps^2) := by
  have e : eps^2 = dec 250000000 := by
    rw [Cap77.eps_power]
    exact (dec_mul 125000000 2).symm
  rw [e]
  have h := logdec 250000000
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem Wclose (h : Disk x y) (hl : eps^2 ≤ |L y|) : |W y - 1| ≤ 10^15*eps := by
  have hp := (pow_pos eps_pos 2).trans_le hl
  have he := Real.log_le_sub_one_of_pos hp
  have hf := log_eps2.trans (Real.log_le_log (pow_pos eps_pos _) hl)
  rw [Real.log_abs] at he hf
  have a : -2500000000*eps ≤ Real.log (L y)*eps := mul_le_mul_of_nonneg_right hf eps_pos.le
  have b : Real.log (L y)*eps ≤ 2*eps := mul_le_mul_of_nonneg_right (by linarith only [he,h.Lsmall]) eps_pos.le
  have hw : W y ≤ 3 := h.Wsmall (abs_pos.mp hp)
  have lo := Real.add_one_le_exp (2789*eps*Real.log (L y))
  have up := Real.add_one_le_exp (-(2789*eps*Real.log (L y)))
  change _ ≤ W y at lo
  rw [Real.exp_neg,←one_div] at up
  have hh := (le_div_iff₀ (Wpos y)).mp up
  have h₁ := mul_le_mul_of_nonneg_right b (Wpos y).le
  have h₂ := mul_le_mul_of_nonneg_left hw eps_pos.le
  rw [abs_le]
  constructor <;> linarith only [a,lo,hh,h₁,h₂,eps_pos]

theorem Wlo (h : Disk x y) (hl : eps^2 ≤ |L y|) : 1/2 ≤ W y := by
  linarith only [(abs_le.mp (Wclose h hl)).1,eps_small]

theorem Low.reg (hl : Low x y) (hw : 1/2 ≤ W y) {n : ℕ} (hn : dec n ≤ Q x y) :
    dec (n*2789)*|K x y| ≤ 2*g := by
  have hz : dec (n*2789) ≤ z x y^2789 := by
    rw [dec_mul];exact pow_le_pow_left₀ (dec_pos _).le (hn.trans (le_max_left _ _)) _
  have he := mul_le_mul hw hz (dec_pos _).le (Wpos y).le
  have hh := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hl
  linarith only [hh]

theorem Low.flat (hl : Low x y) (h : Disk x y) (he : eps^2 ≤ |L y|) (hq : 1/100 ≤ Q x y) :
    |K x y| ≤ cut := by
  have hb := hl.reg (Wlo h he) ((show dec 2 ≤ 1/100 by norm_num [dec]).trans hq)
  have hu : 2*g ≤ dec (2*2789)*cut := by
    have hi : 10^1*g ≤ dec (2*2789+30300) := small (by decide)
    rw [dec_add] at hi
    change 10^1*g ≤ dec (2*2789)*cut at hi
    linarith only [hi,gpos]
  exact le_of_mul_le_mul_left (hb.trans hu) (dec_pos _)

theorem Low.pressed (hl : Low x y) (h : Disk x y) (hk : band ≤ |K x y|)
    (hq : 1/1000 ≤ Q x y) : |L y| < eps^2 := by
  by_contra! he
  have hb := hl.reg (Wlo h he) ((show dec 3 ≤ 1/1000 by norm_num [dec]).trans hq)
  have hh : dec (3*2789)*dec 9 ≤ 2*g :=
    (mul_le_mul_of_nonneg_left ((show dec 9 ≤ band by norm_num [dec,band]).trans hk) (dec_pos _).le).trans hb
  rw [← dec_add] at hh
  have hi : 10^1*g ≤ dec (3*2789+9) := small (by decide)
  linarith only [hh,hi,gpos]
end Clear

end
end Quartic77.Upper
