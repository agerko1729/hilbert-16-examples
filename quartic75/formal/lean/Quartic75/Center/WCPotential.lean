import Quartic75.Center.WCData
import Quartic75.Center.CCNominalPath

/-!
# Reducing the wide chord by an exact differential

We subtract the differential of the same function on the wall and
on the level. On the wall the reduced form has density num/den.
On the level a primitive of the reduced form is potential - base.
-/

namespace WideChord
open Quartic75 Dyadic Set
open Cap75.Nominal.Oval (potential potential_deriv)
open Dyadic.ChordForm (wallPsi wallU wallW height)
noncomputable section
set_option autoImplicit false

def base (U W : ℝ) := ChordForm.primitive U W - (Data.g:ℝ)*Chart.m / Aux.Q U W

theorem wall_base_deriv {x : ℝ} (hq : 0 < Q x) (hk : 0 < K x) (hf : deriv f x = df x) :
    HasDerivAt (fun t => base (wallU t) (wallW t)) (wallPsi x - wall x) x := by
  have h₁ := ChordForm.wall_deriv hq.ne' hk.ne'
  have h₂ := (hasDerivAt_const x ((Data.g:ℝ)*Chart.m)).div (ChordForm.wall_Q_deriv x) hq.ne'
  apply (h₁.sub h₂).congr_deriv
  change deriv Contact.height x = df x at hf
  rw [hf]
  unfold wall MidChord.num MidChord.den MidChord.df ChordForm.wallF ChordForm.F ChordForm.dzCoeff
  simp only [MidChord.Q,MidChord.K,show Aux.Q (wallU x) (wallW x) = Contact.Q x from rfl,
    show Aux.K (wallU x) (wallW x) = Contact.K x from rfl]
  have hm := Chart.m_pos
  change 0 < Contact.Q x at hq
  change 0 < Contact.K x at hk
  field_simp
  ring

theorem level_base_deriv {U W : ℝ → ℝ} {t i j F : ℝ}
    (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t))
    (hf : height (U t) (W t) = F) (hd : ChordForm.df (U t) (W t) i j = 0)
    (he : Aux.dQ (U t) (W t) i j = 1) :
    HasDerivAt (fun z => potential F (U z) (W z) - base (U z) (W z))
      ((ChordForm.H₂ (Aux.Q (U t) (W t)) * U t - ChordForm.H₁ (Aux.Q (U t) (W t)) * W t) /
        (Aux.Q (U t) (W t)^2 * Aux.K (U t) (W t))) t := by
  have h₁ := potential_deriv 0 hu hw hz hk hf hd
  have h₂ := ChordForm.primitive_deriv 0 hu hw hz.ne' hk.ne'
  have h₃ := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (ChordForm.Q_deriv hu hw) hz.ne'
  apply (h₁.sub (h₂.sub h₃)).congr_deriv
  rw [hd,he]
  unfold ChordForm.dzCoeff
  ring

#print axioms wall_base_deriv
#print axioms level_base_deriv
end
end WideChord

