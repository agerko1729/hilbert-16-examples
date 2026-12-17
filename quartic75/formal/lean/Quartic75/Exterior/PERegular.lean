import Quartic75.Exterior.PEContact
import Quartic75.Low.LOWallFrac

/-! # Algebraic removal of the near ellipse pole -/
namespace PeakEarly
noncomputable section
open Quartic75 Dyadic Set
open LowChord.Fractions (sl sr)
set_option autoImplicit false
variable {u : ℝ}

def regular (u : ℝ) :=
  (LowChord.Fractions.S u-(Data.g:ℝ)*Chart.m*Q' u)/Q u^2 - sl*Chart.m*Q' u/Q u +
  (sl-sr)/(epX true-u)

def approxWall (F : ℝ) :=
  (∫ t in l F..epX false, regular t) + B (l F)/K (l F) - sl - (Data.g:ℝ)/Ym

private theorem split_der (u : ℝ) : K' u = Contact.a*((epX true-u)-(u-epX false)) := by
  have hv := hasDerivAt_id' u
  have hd := ((hv.sub_const (epX false)).const_mul Contact.a).mul (hv.const_sub (epX true))
  have he : K = fun t => Contact.a*(t-epX false)*(epX true-t) := funext LowChord.K_split
  have h := LateChord.Wall.kd u
  rw [he] at h
  have hh := h.unique hd
  linarith only [hh]

theorem regular_eq (hq : 0 < Q u) (he : u < epX false) :
    regular u = LateChord.corrected sl u := by
  have hl := (sub_neg.mpr he).ne
  have hr := (sub_pos.mpr (he.trans LowChord.ep_order)).ne'
  have ha := Contact.a_pos.ne'
  have hk : K u ≠ 0 := by rw [LowChord.K_split]; exact mul_ne_zero (mul_ne_zero ha hl) hr
  have hh : R u = LowChord.Fractions.N u / (K u * Q u^2) - (Data.g:ℝ)*Chart.m*Q' u/Q u^2 := by
    unfold R LateChord.num
    rw [LowChord.Fractions.N_eq]
    field_simp [Chart.m_pos.ne']
  rw [regular,LateChord.corrected,hh,LowChord.Fractions.divided,LowChord.Fractions.affine,
    LowChord.K_split,split_der]
  field_simp
  ring

end
end PeakEarly
