import Quartic75.Tangency.DYJets
import Quartic75.Tangency.DYBox

/-!
# Finite chord arithmetic at the unique central tangency

The numbers in `raw` are the algebraic expressions in DYJets. The
identification of those expressions with the Taylor series of the chord
integral is proved in DYCertified.
-/

namespace Dyadic.Result
noncomputable section
open Dyadic.Jets Dyadic.Contact Quartic75.ChordSigns

set_option maxRecDepth 12000
set_option exponentiation.threshold 512

def raw : ℕ → ℝ
  | 3 => raw3.val xi
  | 5 => raw5.val xi
  | 7 => raw7.val xi
  | 9 => raw9.val xi
  | 11 => raw11.val xi
  | 13 => raw13.val xi
  | 15 => raw15.val xi
  | 17 => raw17.val xi
  | 19 => raw19.val xi
  | 21 => raw21.val xi
  | 23 => raw23.val xi
  | 25 => raw25.val xi
  | _ => 0

def d (k : ℕ) : ℝ :=
  10^386 * (Quartic75.Data.ordinaryScale:ℝ)^k * raw k

private theorem castScale (k : ℕ) (w : ℝ) :
    (↑(10^386:ℕ):ℝ) * (Quartic75.Data.ordinaryScale:ℝ)^k * w =
      10^386 * (Quartic75.Data.ordinaryScale:ℝ)^k * w := by
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem scale3 : d3.val xi = d 3 := castScale 3 (raw3.val xi)
theorem scale5 : d5.val xi = d 5 := castScale 5 (raw5.val xi)
theorem scale7 : d7.val xi = d 7 := castScale 7 (raw7.val xi)
theorem scale9 : d9.val xi = d 9 := castScale 9 (raw9.val xi)
theorem scale11 : d11.val xi = d 11 := castScale 11 (raw11.val xi)
theorem scale13 : d13.val xi = d 13 := castScale 13 (raw13.val xi)
theorem scale15 : d15.val xi = d 15 := castScale 15 (raw15.val xi)
theorem scale17 : d17.val xi = d 17 := castScale 17 (raw17.val xi)
theorem scale19 : d19.val xi = d 19 := castScale 19 (raw19.val xi)
theorem scale21 : d21.val xi = d 21 := castScale 21 (raw21.val xi)
theorem scale23 : d23.val xi = d 23 := castScale 23 (raw23.val xi)
theorem scale25 : d25.val xi = d 25 := castScale 25 (raw25.val xi)

def table (i : Fin 8) : ℝ := d (2*i.val + 3)

theorem table_values (i : Fin 8) : coefs xi i = table i := by
  fin_cases i
  · exact scale3
  · exact scale5
  · exact scale7
  · exact scale9
  · exact scale11
  · exact scale13
  · exact scale15
  · exact scale17

/-- The strict floor comparisons at the fixed contact. -/
theorem floors (i : Fin 8) :
    (floorNumerator i : ℝ) < 10^10 * table i ∧
    10^10 * table i < (floorNumerator i : ℝ) + 1 := by
  rw [← table_values i]
  exact Jets.floors xi xi_within i

theorem enclosed : encloses table :=
  fun i => ⟨(floors i).1.le, (floors i).2.le⟩

def tailBound : ℝ :=
  19 * 6^16 * |d 19| + 21 * 6^18 * |d 21| + 23 * 6^20 * |d 23| +
  25 * 6^22 * |d 25| + 54 * 10^386 * (2000 * (Quartic75.Data.ordinaryScale:ℝ))^27

/-- Numerical inequality for the finite majorant. An analytic argument
    is needed to apply this majorant to the entire Taylor series. -/
theorem tail : tailBound < 1/10^17 := by
  have h := Jets.tail xi xi_within
  change (↑(53601088241664:ℕ):ℝ) * |d19.val xi| +
    (↑(2132759090036736:ℕ):ℝ) * |d21.val xi| +
    (↑(84091644121448448:ℕ):ℝ) * |d23.val xi| +
    (↑(3290542596056678400:ℕ):ℝ) * |d25.val xi| +
    (↑(54:ℕ):ℝ) * ((↑(10^386:ℕ):ℝ) *
      ((↑(2000:ℕ):ℝ) * (Quartic75.Data.ordinaryScale:ℝ))^27) < _ at h
  rw [scale19,scale21,scale23,scale25,Nat.cast_pow] at h
  unfold tailBound
  rw [_root_.mul_assoc (54:ℝ)]
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h


end
end Dyadic.Result

