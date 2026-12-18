import Quartic77.Upper.Exterior.RayMark
import Quartic77.Upper.Detect.Crests

/-! # Tolerance for recentering the peak deficit on the actual section -/
namespace Quartic77.Upper.Detect.Ray
open Quartic77.Fixed Set
open Cap77 (eps eps_pos)
open Clear (dec dec_le)
noncomputable section
set_option autoImplicit false
variable {x y F : ℝ} {j : Bool}

theorem drift_le : drift ≤ 1/10^9 := by
  rw [←one_div_pow]
  exact dec_le (by decide)

theorem wall_offset : |eps*Real.log eps| ≤ 1/10^9 := by
  have he := Clear.log_eps2
  rw [Real.log_pow] at he
  push_cast at he
  have hl := mul_le_mul_of_nonneg_left he eps_pos.le
  have hh := Clear.esmall 9 10 (by decide)
  have hu : eps ≤ 1 := Full77.Touch.e1
  rw [abs_le]
  refine ⟨?_,(mul_nonpos_of_nonneg_of_nonpos eps_pos.le (Real.log_nonpos eps_pos.le hu)).trans (by positivity)⟩
  rw [dec,one_div_pow] at hh
  linarith only [hl,hh,eps_pos]

private theorem log_near {x y : ℝ} (hx : 0 < x) (hy : dec 36003 < y)
    (hd : x-y ≤ 400*eps) : Real.log x-Real.log y ≤ 1/10^9 := by
  have hp := (Clear.dec_pos _).trans hy
  rw [←Real.log_div hx.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hp)).trans (sub_le_iff_le_add.mpr ?_)
  apply (div_le_iff₀ hp).mpr
  linarith only [hy,hd,Clear.esmall 36003 12 (by decide),eps_pos]

theorem energy_near (h : Clear.Safe x y) : |Fixed.Aux.fstar x y-f x y| ≤ 1/10^9 := by
  have ht := h.disk.shift_bound
  change |Clear.Ks x y-K x y| ≤ 400*eps at ht
  have hh := (abs_sub_abs_le_abs_sub (Clear.Ks x y) (K x y)).trans ht
  rw [abs_sub_comm] at ht
  have hg := (abs_sub_abs_le_abs_sub (K x y) (Clear.Ks x y)).trans ht
  have hr : dec 36003 < |K x y| := (dec_le (by decide)).trans_lt h.lowerK
  have hs := h.lowerKs
  have h₁ := log_near ((Clear.dec_pos _).trans hs) hr hh
  have h₂ := log_near ((Clear.dec_pos _).trans hr) hs hg
  rw [Real.log_abs (K x y)] at h₁ h₂
  have he : (Data.nu:ℝ)=1/2789 := by rw [←Chart.m_eq]; simp only [Data.nu,Chart.m,Rat.cast_div,Rat.cast_one]
  change |Real.log (Q x y) + (Data.nu:ℝ)*Real.log |Clear.Ks x y| -
    (Real.log (Q x y) + Real.log (K x y)/Chart.m)| ≤ _
  rw [he,Chart.m_eq,abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem deficit (h : Spot F x y) (j : Bool) :
    |Peak77.Physical.deficit j (x,y) - (Peak77.F0-F)| ≤ 1/10^6 := by
  have he := abs_le.mp (energy_near h.toSafe)
  have hf := abs_le.mp h.near
  have hk := abs_le.mp wall_offset
  rw [E_eq] at hf
  unfold Peak77.Physical.deficit Peak77.Physical.base
  change |Peak77.F0+(if j then 0 else eps*Real.log eps)-(Fixed.Aux.fstar x y+eps*Real.log (L y))-
    (Peak77.F0-F)| ≤ _
  split <;> rw [abs_le] <;> constructor <;> linarith only [he.1,he.2,hf.1,hf.2,hk.1,hk.2,drift_le]

theorem zmin (h : Spot F x y) (he : Peak77.F0-F ∈ Peak77.Ray.safe j) :
    Peak77.zmin j ≤ Q x y := by
  have hp : |K x y| ≤ 60 := h.disk.rot.Kb
  have ht := Real.log_le_sub_one_of_pos (abs_pos.mpr h.negative.ne)
  rw [Real.log_abs] at ht
  have hv := h.raw
  unfold f at hv
  rw [Chart.m_eq] at hv
  have hl : Peak77.F0-F ≤ Peak77.hi j-1/100000 := he.2
  apply le_of_not_gt
  intro hn
  have ho := Real.log_lt_log h.posQ hn
  cases j
  · have hh := (show Low77.LogOK 40 40 1000 (-323) (-320) 100 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
    change Real.log (Q x y) < Real.log (40/1000) at ho
    change Peak77.F0-F ≤ 293/100-1/100000 at hl
    push_cast at hh
    linarith only [hh.2,hp,ht,hv,hl,ho,drift_le,Lower77.Box.F0fit.1]
  · have hh := (show Low77.LogOK 875 875 1000 (-135) (-130) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
    change Real.log (Q x y) < Real.log (875/1000) at ho
    change Peak77.F0-F ≤ 1/1000-1/100000 at hl
    push_cast at hh
    linarith only [hh.2,hp,ht,hv,hl,ho,drift_le,Lower77.Box.F0fit.1]

end
end Quartic77.Upper.Detect.Ray
