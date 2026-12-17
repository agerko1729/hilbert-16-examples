import Quartic75.Tangency.DYFormula

/-!
# Checking the finite recurrence against the enclosed expressions

The local tactic emits Eq.refl on the left side. The kernel checks
definitional equality with the right side. This avoids duplicating a
large conversion in the elaborator. No computation is accepted on trust.
-/
namespace ChordFormula
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option Elab.async false

open Lean Elab Tactic Meta in
elab "chord_refl" : tactic => do
  let goal ← getMainGoal
  let some (_, x, _) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl x)
  replaceMainGoal []

private theorem match3 : coefficient 1 = Dyadic.Result.raw 3 := by chord_refl
private theorem match5 : coefficient 2 = Dyadic.Result.raw 5 := by chord_refl
private theorem match7 : coefficient 3 = Dyadic.Result.raw 7 := by chord_refl
private theorem match9 : coefficient 4 = Dyadic.Result.raw 9 := by chord_refl
private theorem match11 : coefficient 5 = Dyadic.Result.raw 11 := by chord_refl
private theorem match13 : coefficient 6 = Dyadic.Result.raw 13 := by chord_refl
private theorem match15 : coefficient 7 = Dyadic.Result.raw 15 := by chord_refl
private theorem match17 : coefficient 8 = Dyadic.Result.raw 17 := by chord_refl
private theorem match19 : coefficient 9 = Dyadic.Result.raw 19 := by chord_refl
private theorem match21 : coefficient 10 = Dyadic.Result.raw 21 := by chord_refl
private theorem match23 : coefficient 11 = Dyadic.Result.raw 23 := by chord_refl
private theorem match25 : coefficient 12 = Dyadic.Result.raw 25 := by chord_refl

/-- Agreement for all twelve algebraic expressions. -/
theorem agreement (i : Fin 12) : coefficient (i.val+1) = Dyadic.Result.raw (2*i.val+3) := by
  fin_cases i
  · exact match3
  · exact match5
  · exact match7
  · exact match9
  · exact match11
  · exact match13
  · exact match15
  · exact match17
  · exact match19
  · exact match21
  · exact match23
  · exact match25

def scaled (k : ℕ) : ℝ :=
  10^386 * (Quartic75.Data.ordinaryScale:ℝ)^k * coefficient ((k-1)/2)

theorem scaled_agreement (i : Fin 12) :
    scaled (2*i.val+3) = Dyadic.Result.d (2*i.val+3) := by
  unfold scaled Dyadic.Result.d
  rw [show (2*i.val+3-1)/2 = i.val+1 by omega, agreement i]

def coefficients (i : Fin 8) := scaled (2*i.val+3)

open Quartic75.ChordSigns

theorem floors (i : Fin 8) :
    (floorNumerator i : ℝ) < 10^10 * coefficients i ∧
    10^10 * coefficients i < (floorNumerator i : ℝ) + 1 := by
  have hs : coefficients i = Dyadic.Result.table i :=
    scaled_agreement (Fin.castLE (by decide) i)
  rw [hs]
  exact Dyadic.Result.floors i

theorem enclosed : encloses coefficients :=
  fun i => ⟨(floors i).1.le, (floors i).2.le⟩

theorem finite_tail :
    19 * 6^16 * |scaled 19| + 21 * 6^18 * |scaled 21| + 23 * 6^20 * |scaled 23| +
      25 * 6^22 * |scaled 25| + 54 * 10^386 * (2000 * (Quartic75.Data.ordinaryScale:ℝ))^27
      < 1/10^17 := by
  have h19 : scaled 19 = Dyadic.Result.d 19 := scaled_agreement 8
  have h21 : scaled 21 = Dyadic.Result.d 21 := scaled_agreement 9
  have h23 : scaled 23 = Dyadic.Result.d 23 := scaled_agreement 10
  have h25 : scaled 25 = Dyadic.Result.d 25 := scaled_agreement 11
  rw [h19,h21,h23,h25]
  exact Dyadic.Result.tail


end
end ChordFormula

