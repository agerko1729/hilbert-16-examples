import Quartic77.Upper.Clearance

/-! Consequences of clearance for the two conics and the two perturbed denominators. -/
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
structure Safe (x y : ℝ) : Prop where
  disk : Disk x y
  off : L y ≠ 0
  lower : dec 36001 < mass x y

theorem Safe.posQ (h : Safe x y) : 0 < Q x y := by
  by_contra! hn
  have hm := h.lower
  simp [mass,z,max_eq_right hn] at hm
  exact (dec_pos _).not_gt hm

theorem Safe.z_eq (h : Safe x y) : z x y = Q x y := max_eq_left h.posQ.le
theorem Safe.nzK (h : Safe x y) : K x y ≠ 0 := by
  intro he
  have hm := h.lower
  rw [mass,he,abs_zero,mul_zero] at hm
  exact (dec_pos _).not_gt hm
theorem Safe.lowerQ (h : Safe x y) : dec 13 < Q x y := by
  by_contra! hn
  have hu := pow_le_pow_left₀ h.posQ.le hn 2789
  rw [←dec_mul] at hu
  have hw := mul_le_mul (h.disk.Wsmall h.off) hu (pow_nonneg h.posQ.le _) (by norm_num)
  have hk : |K x y| ≤ 60 := h.disk.rot.Kb
  have ht := mul_le_mul hw hk (abs_nonneg _) (mul_nonneg (by norm_num) (dec_pos _).le)
  have h₁ := h.lower
  rw [mass,h.z_eq] at h₁
  have he : 10^3*dec (13*2789) ≤ dec 36001 := small (by decide)
  linarith only [h₁,ht,he,dec_pos (13*2789)]

theorem Safe.lowerBoth (h : Safe x y) : dec 36002 < Q x y*|K x y| := by
  have ht : W y*z x y^2788 ≤ 3 := h.disk.Wz h.off _
  have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg h.posQ.le (abs_nonneg (K x y)))
  have hu : mass x y ≤ 3*(Q x y*|K x y|) := by
    rw [mass,show z x y^2789=z x y^2788*z x y from pow_succ _ _,h.z_eq]
    rw [h.z_eq] at hh
    simpa only [mul_assoc] using hh
  linarith only [h.lower,hu,small (n:=36001) (k:=1) (m:=36002) (by decide),dec_pos 36002]

theorem Safe.lowerK (h : Safe x y) : dec 36002 < |K x y| :=
  h.lowerBoth.trans_le (mul_le_of_le_one_left (abs_nonneg _) (Qle _ _))

theorem Safe.lowerKs (h : Safe x y) : dec 36003 < |Ks x y| := by
  have hh : |Ks x y-K x y| ≤ 400*eps := h.disk.shift_bound
  rw [abs_sub_comm] at hh
  linarith only [abs_sub_abs_le_abs_sub (K x y) (Ks x y),hh,h.lowerK,esmall 36003 3 (by decide),
    small (n:=36002) (m:=36003) (k:=1) (by decide),eps_pos]

theorem Safe.lowerH (h : Safe x y) : dec 36003 < |H x y| := by
  have hh : |H x y-Q x y*K x y| ≤ 1100*eps := h.disk.H_bound
  rw [abs_sub_comm] at hh
  have hu := abs_sub_abs_le_abs_sub (Q x y*K x y) (H x y)
  rw [abs_mul,abs_of_pos h.posQ] at hu
  linarith only [hu,hh,h.lowerBoth,esmall 36003 4 (by decide),
    small (n:=36002) (m:=36003) (k:=1) (by decide),eps_pos]

def energy (x y : ℝ) := Real.log (Q x y) + Real.log (K x y)/2789 + eps*Real.log (L y)
theorem Safe.log_eq (h : Safe x y) : Real.log (mass x y) = 2789*energy x y := by
  rw [mass,h.z_eq,Real.log_mul (mul_ne_zero (Wpos y).ne' (pow_ne_zero _ h.posQ.ne')) (abs_ne_zero.mpr h.nzK),
    Real.log_mul (Wpos y).ne' (pow_ne_zero _ h.posQ.ne'),Real.log_abs,Real.log_pow,W,Real.log_exp,energy]
  push_cast
  ring

theorem Safe.nearJ (h : Safe x y) : abs (|J x y|-mass x y) ≤ 3300*eps := by
  have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans (h.disk.Jb h.off)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (Wpos _).le (pow_nonneg (znn _ _) _))] at hh
  exact hh
end Clear

open Quartic75.Dynamics
theorem ChartLoop.safe {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ) (t : ℝ) :
    Clear.Safe (l.x t) (l.y t) := ⟨l.inside t,l.off t,l.clearance hp t⟩

end
end Quartic77.Upper
