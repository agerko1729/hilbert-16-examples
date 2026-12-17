import Quartic75.Exterior.EASpeedRoot
import Quartic75.Exterior.EACoordsGap

/-! # Ordinary variation bounds, uniform up to the two ellipse edges -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀

lemma mcut : 0 < M-cut := by norm_num [M,cut]
lemma step_der {v : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun y => step (f y)) (v/(M-cut)) x :=
  (hf.sub_const cut).div_const _

lemma step_cube {v : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun y => stretch false (step (f y))) (3*(max (step ω) 0)^2 * (v/(M-cut))) x := by
  rw [←stretch_deriv_nominal]
  exact (((stretch_smooth false).differentiable (by norm_num) (step ω)).hasDerivAt).comp
    (h:=fun y => step (f y)) x (step_der hf)

lemma step_rate (hf : Speed f x 1) : Speed (fun y => step (f y)) x 100 :=
  ((hf.subc cut).divc mcut).le (by norm_num [M,cut])

lemma excess (j : Bool) (y : ℝ) : 0 ≤ R0 j y-M ∧ R0 j y-M ≤ 1 := by
  unfold M
  constructor <;> linarith only [(R0_bounds j y).1,(R0_bounds j y).2]

lemma Z_der {v t : ℝ} (hf : HasDerivAt f v x) (hr : HasDerivAt (fun y => R0 j (g y)) t x) :
    HasDerivAt (fun y => Z j (f y) (g y))
      (v + (t*(max (step ω) 0)^3 + (q₀-M)*(3*(max (step ω) 0)^2*(v/(M-cut))))) x :=
  hf.add ((hr.sub_const M).mul (step_cube hf))

lemma low_Z {v : ℝ} (hf : HasDerivAt f v x) (hg : Speed g x 3) (hs : ω ≤ cut) :
    HasDerivAt (fun y => Z j (f y) (g y)) v x := by
  have h := Z_der hf (qR0 j hg).hd
  have he : step ω ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) mcut.le
  rw [max_eq_right he] at h
  simpa using h

lemma qZ (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => Z j (f y) (g y)) x (10^5) := by
  have he : |max (step ω) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (step_le hw.2) zero_le_one
  have hd : |deriv f x/(M-cut)| ≤ 100 := by
    rw [abs_div,abs_of_pos mcut,div_le_iff₀ mcut,M,cut]
    linarith only [hf.bound]
  have hq : Speed (fun y => stretch false (step (f y))) x 300 := by
    refine ⟨_,step_cube hf.hd,?_⟩
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _ ≤ 3*(1:ℝ)^2*100 := by gcongr
      _ = _ := by norm_num
  have hh : |stretch false (step ω)| ≤ 1 := by
    rw [stretch_nominal,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) he
  have hr := ((qR0 j hg).subc M).mul hq (small le_rfl (excess j u₀)) hh
  exact (hf.add hr).le (by norm_num)

lemma qcoeff (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) (hs : cut ≤ ω) : Speed (fun y => coeff j (f y) (g y)) x (10^7) := by
  have ht := step_rate hf
  have hh : |step ω| ≤ 1 := small le_rfl ⟨step_nn hs,step_le hw.2⟩
  have hq := (ht.cadd 1).add (ht.sq hh)
  have hv : |1+step ω+(step ω)^2| ≤ 3 := by
    have hb := step_nn hs
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [step_le hw.2,hb]
  have hr := ((qR0 j hg).subc M).mul hq (small le_rfl (excess j u₀)) hv
  exact ((hr.divc mcut).cadd 1).le (by norm_num [M,cut])

lemma qD {P Q : ℝ} (hg : Speed g x 3) (hz : Speed (fun y => Z j (f y) (g y)) x P)
    (hp : 0 < Q) (hh : Q ≤ b) :
    Speed (fun y => D j (f y) (g y)) x (((26/100)^2*12+P)/(2*Q)) := by
  have hb : |d^2| ≤ (26/100)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) db _
  have hy := ((ay j hg).sq (ny_bound j u₀)).cmul hb
  exact (((hy.cadd (1-d^2)).sub hz).sqrt hp hh).le (by ring_nf; exact le_rfl)

lemma qlam {P : ℝ} (hg : Speed g x 3) (hz : Speed (fun y => D j (f y) (g y)) x P) :
    Speed (fun y => lam j (f y) (g y)) x (2+P) :=
  (((ay j hg).cmul db).add hz).le (by linarith)

lemma qW {P : ℝ} (hg : Speed g x 3) (hl : Speed (fun y => lam j (f y) (g y)) x P)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => W j (f y) (g y)) x (P+16) := by
  have hv := hl.mul (aw j hg) (small (by norm_num) (lam_bounds hw)) (nw_bound j u₀)
  exact (hv.cadd (-(d*c))).le (by linarith)

lemma qJ (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => J j (f y) (g y)) x (10^10) := by
  have hh := D_bounds (j:=j) (u:=u₀) hw
  have hd := qD hg (qZ j hf hg hw) (by norm_num) hh.1
  have hla := (qlam hg hd).add (qright j hg)
  have hld := hd.add (qD0 j hg)
  have h₁ := small (by norm_num) (a_bounds j u₀)
  have h₂ : |lam j ω u₀+lam1 j u₀| ≤ 3 := by
    have h := lam_bounds (j:=j) (u:=u₀) hw
    have h' := lam1_bounds j u₀
    rw [abs_le]; constructor <;> linarith only [h.1,h.2,h'.1,h'.2]
  have h₃ : 1/10 ≤ D j ω u₀+D0 j u₀ := by linarith only [hh.1,(D0_bounds j u₀).1]
  have h₄ := small (by norm_num) (J_bounds (j:=j) (u:=u₀) hw)
  exact (((qa j hg).mul hla h₁ h₂).div hld (by norm_num) h₃ h₄).le (by norm_num)

end Speed
end
end Annular75
