import Quartic75.Exterior.PECrestBound
import Quartic75.Exterior.EPNominalArc

/-! # Identifying the scaled integrals at the two nearby heights -/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set
set_option autoImplicit false
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1
variable {F x s : ℝ}

theorem b_band (ht : Good F) : b F ∈ band :=
  ⟨by linarith only [ht.crest.1],by linarith only [ht.crest.2]⟩

theorem z_zero (x : ℝ) : z x 0 = x := by unfold z; ring
theorem z_one (x : ℝ) : z x 1 = Ym := by unfold z h; ring
theorem z_der_s (x s : ℝ) : HasDerivAt (z x) (-2*h x*s) s := by
  apply ((((hasDerivAt_id' s).pow 2).const_mul (h x)).const_sub x).congr_deriv
  norm_num
  ring

theorem D_id (x s : ℝ) : s^2*D x s = E x s-1 := by
  by_cases hz : s = 0
  · simp [hz,E,z_zero]
  · exact mul_div_cancel₀ _ (pow_ne_zero _ hz)

theorem P_mix (F x : ℝ) : kAt F x*P x = weight F/A^m := by
  unfold kAt P weight
  rw [Real.rpow_def_of_pos EllipseRef.A_pos,← Real.exp_add,← Real.exp_sub]
  congr 1
  ring

theorem K_mix (F x s : ℝ) : kAt F x*E x s = kAt F (z x s) := by
  unfold kAt E
  rw [← Real.exp_add]
  congr 1
  ring

theorem gap (x : ℝ) : q*(1-x)-1 = q*(A-x) := Locate.gap_eq _

theorem rad_eq (x s : ℝ) : s^2*rad x s = (q*(1-z x s)-1-q*(A-x)*E x s)/delta := by
  rw [gap,rad,show E x s = 1+s^2*D x s by linarith only [D_id x s]]
  unfold z
  ring

theorem U_mix (ht : Good F) (hs : s ∈ I) :
    uAbs F (z (b F) s) = s*V (b F) s := by
  unfold uAbs
  rw [← K_mix,← ht.turns.hi,gap (b F),← rad_eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.1]
  rfl

theorem ue_mix (hs : s ∈ I) : ue (z A s) = s*V A s := by
  have he := rad_eq A s
  simp only [sub_self,mul_zero,zero_mul,sub_zero] at he
  unfold ue
  rw [← he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.1]
  rfl

theorem f_turn (ht : Good F) (hs : s ∈ I) :
    f (b F) s = weight F/A^m*(uD F (z (b F) s)*(2*h (b F)*s)) := by
  have hk := (Peak75.Nominal.kAt_pos F (z (b F) s)).ne'
  rw [← P_mix F (z (b F) s),uD,U_mix ht hs,f,G]
  field_simp

theorem f_ellipse (hs : s ∈ I) :
    f A s = 1/A^m*(eU (z A s)*(2*h A*s)) := by
  have hz := box_pos (z_mem A_band hs)
  have he : P (z A s) = (z A s)^m/A^m := by
    unfold P
    rw [Real.rpow_def_of_pos hz,Real.rpow_def_of_pos EllipseRef.A_pos,← Real.exp_sub]
    congr 1
    ring
  rw [f,G,he,eU,Real.rpow_sub hz,Real.rpow_two,ue_mix hs]
  ring

private theorem pull (hx : x ∈ band) {c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s, 0 < s → ContinuousAt g s)
    (hf : ∀ s ∈ I, f x s = c*(g (z x s)*(2*h x*s))) :
    J x = c*(∫ y in Ym..x, g y) := by
  have hc : ContinuousOn g (z x '' uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨s,hs,rfl⟩
    exact (hg _ (box_pos (z_mem hx hs))).continuousWithinAt
  have he := intervalIntegral.integral_comp_mul_deriv' (fun s _ => z_der_s x s)
    (show ContinuousOn (fun s => -2*h x*s) (uIcc (0:ℝ) 1) by fun_prop) hc
  simp only [z_zero,z_one,Function.comp_apply] at he
  unfold J
  rw [intervalIntegral.integral_symm x Ym,← he,← neg_mul_eq_mul_neg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  rw [hf s hs]
  ring

theorem J_turn (ht : Good F) :
    J (b F) = (weight F/A^m) * (∫ y in Ym..b F, uD F y) :=
  pull (b_band ht) (fun _ h => Peak75.Nominal.uD_cont F h) (fun _ hs => f_turn ht hs)

theorem J_ellipse : J A = (1/A^m)*(∫ y in Ym..A, eU y) :=
  pull A_band (fun _ _ => eU_cont.continuousAt) (fun _ hs => f_ellipse hs)

def diff (x : ℝ) := (J x-J A)/(x-A)
def reduced (x : ℝ) := -2/q * (diff x / P x)

theorem eq_reduced (ht : Good F) : crest F = reduced (b F) := by
  have hp := P_mix F (b F)
  rw [← ht.turns.hi,gap] at hp
  have hn := (Real.rpow_pos_of_pos EllipseRef.A_pos m).ne'
  have he : weight F = q*(A-b F)*P (b F)*A^m := ((eq_div_iff hn).mp hp).symm
  unfold crest reduced diff
  rw [J_turn ht,J_ellipse,he]
  field_simp [(Peak75.Coords.q_pos).ne',(P_pos (b F)).ne',
    (sub_pos.mpr ht.crest.2).ne',(sub_neg.mpr ht.crest.2).ne]
  ring

#print axioms eq_reduced
end
end PeakEarly.Crest
