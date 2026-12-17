import Quartic75.Exterior.PEPanel
import Quartic75.Exterior.PEWallIntegral
import Quartic75.Exterior.PECrestTangent

/-! # Integral enclosures for the regular wall and the top correction -/
namespace PeakEarly.Verify
noncomputable section
open Quartic75 Set
set_option autoImplicit false
variable {F s jf v : ℝ}
local notation "I" => Icc (0:ℝ) 1

private theorem clear_den {D N v : ℝ} (hd : 1/100 ≤ D) (hv : |D*v-N| ≤ tol) :
    |v-N/D| ≤ 100*tol := by
  have hp : 0 < D := by linarith only [hd]
  rw [show D*v-N = D*(v-N/D) by field_simp,abs_mul,abs_of_pos hp] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hd (abs_nonneg (v-N/D))]

private def wallFun (F s : ℝ) := (wallC F).gap * regular ((wallC F).line s)

private theorem wall_mem (ht : Good F) (hs : s ∈ I) : (wallC F).line s ∈ Sizes.band := by
  have hl := ht.contacts.order.trans ht.right.2
  have hp := (sub_nonneg.mpr hl.le)
  change l F+(epX false-l F)*s ∈ Sizes.band
  exact ⟨by linarith only [(Sizes.lmem ht).1,mul_nonneg hp hs.1],
    by linarith only [Sizes.epmem.2,mul_le_mul_of_nonneg_left hs.2 hp]⟩

private theorem wall_cont (ht : Good F) : ContinuousOn (wallFun F) I := by
  intro s hs
  have hh := (regular_diff (wall_mem ht hs)).continuousAt
  have hl : ContinuousAt (wallC F).line s := by unfold Curve.line; fun_prop
  exact (continuousAt_const.mul (hh.comp hl)).continuousWithinAt

private theorem wall_est (ht : Good F) : Estimate (wallC F) (wallFun F) (100*tol) := by
  intro s hs d _ j v _ hv
  have hh := wall_mem ht hs
  change |Dreg ((wallC F).line s)*v - d*(wallC F).gap*Nreg ((wallC F).line s)| ≤ tol at hv
  rw [wallFun,regular_formula hh,←mul_assoc,←mul_div_assoc]
  exact clear_den (Dreg_lower hh) hv

private theorem wall_int (F : ℝ) : (∫ s in (0:ℝ)..1, wallFun F s) = part (l F) := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (a:=(0:ℝ)) (b:=1) regular (epX false-l F) (l F)
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [show l F + (epX false - l F) = epX false by ring] at he
  unfold wallFun
  rw [intervalIntegral.integral_const_mul]
  exact he

theorem Sum.wall (p : Sum (wallC F) jf v) (ht : Good F) :
    |v + B (l F)/K (l F) - LowChord.Fractions.sl - (Data.g:ℝ)/Ym - approxWall F| ≤ 1/10^49 := by
  have ha := p.error True.intro (wall_cont ht) (wall_est ht) (by unfold tol; positivity)
  rw [wall_int] at ha
  rw [show v + B (l F)/K (l F) - LowChord.Fractions.sl - (Data.g:ℝ)/Ym - approxWall F =
    v-part (l F) by unfold approxWall part; ring]
  exact ha.trans (by norm_num [tol])

private def dens (u : ℝ) := H₂ (EllipseRef.zu u)/(q*(EllipseRef.zu u)^2)
private def topFun (s : ℝ) := (-2*Crest.v)*dens (Crest.v*s)

private theorem top_lower (hs : s ∈ I) : 1/100 ≤ q*(EllipseRef.zu (Crest.v*s))^2 := by
  rw [←Crest.z_ref]
  have hl := Crest.Ym_bounds.1.trans_le (Crest.z_seg Crest.A_band hs).1
  have hq : 1 ≤ q := by linarith only [Peak75.q_bounds.1]
  exact (show (1:ℝ)/100 ≤ (Crest.z A s)^2 by nlinarith only [hl]).trans
    (le_mul_of_one_le_left (sq_nonneg _) hq)

private theorem top_cont : ContinuousOn topFun I := by
  intro s hs
  have hp : q*(EllipseRef.zu (Crest.v*s))^2 ≠ 0 := by linarith only [top_lower hs]
  have hu : ContinuousAt (fun s => EllipseRef.zu (Crest.v*s)) s := by
    unfold EllipseRef.zu
    fun_prop
  have hh : Continuous H₂ := by unfold H₂ Dyadic.ChordForm.H; fun_prop
  have hv := (hh.continuousAt.comp hu).div ((hu.pow 2).const_mul q) hp
  exact (hv.const_mul (-2*Crest.v)).continuousWithinAt

private theorem top_est : Estimate topC topFun (100*tol) := by
  intro s hs d _ j v _ hv
  change |q*(EllipseRef.zu (Crest.v*s))^2*v + 2*(d*(Crest.v-0))*H₂ (EllipseRef.zu (Crest.v*s))| ≤ tol at hv
  rw [sub_zero,←sub_neg_eq_add] at hv
  have he := clear_den (top_lower hs) hv
  unfold topFun dens
  convert he using 1
  congr 1
  ring

private theorem top_int : (∫ s in (0:ℝ)..1, topFun s) = PeakEarly.top := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) dens Crest.v
  simp only [smul_eq_mul,mul_zero,mul_one] at he
  unfold topFun
  rw [intervalIntegral.integral_const_mul,mul_assoc,he]
  rfl

theorem Sum.top (p : Sum topC jf v) : |v-PeakEarly.top| ≤ 1/10^49 := by
  have hh := p.error True.intro top_cont top_est (by unfold tol; positivity)
  rw [top_int] at hh
  exact hh.trans (by norm_num [tol])

#print axioms Sum.wall
#print axioms Sum.top
end
end PeakEarly.Verify
