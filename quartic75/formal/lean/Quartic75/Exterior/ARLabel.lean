import Quartic75.Exterior.ARProbes
import Quartic75.Exterior.ARTest
import Quartic75.Exterior.EAWindow

/-! # Transport of the three annular windows to the two oriented charts -/
namespace RingChord
open Set
noncomputable section
set_option autoImplicit false

structure Checks : Prop where
  signs : ∀ j, direction j * test (Real.log (start j)) < -1 ∧ 1 < direction j * test (Real.log (stop j))
  slopes : ∀ j {F}, Real.exp F ∈ Icc (start j) (stop j) → 1 < direction j * deriv test F

private theorem unit : 1/Annular75.G ≤ 1 :=
  (div_le_one Annular75.G_pos).mpr Annular75.G_one

private theorem nominal_slope (b : Bool) {h : ℝ} (hh : -h ∈ band) :
    |deriv (Annular75.Nominal.test b) h| = |deriv test (-h)| := by
  have ht := (test_der hh).differentiableAt.hasDerivAt.comp h (hasDerivAt_id' h).neg
  cases b
  · have he : HasDerivAt (Annular75.Nominal.test false) (-(deriv test (-h)*(-1))) h := ht.neg
    rw [he.deriv,mul_neg_one,neg_neg]
  · have he : HasDerivAt (Annular75.Nominal.test true) (deriv test (-h)*(-1)) h := ht
    rw [he.deriv,mul_neg_one,abs_neg]

def Checks.windows (H : Checks) (b : Bool) : Annular75.WindowData b 3 where
  lo j := -Real.log (stop j)
  hi j := -Real.log (start j)
  sign j := if b then -direction j else direction j
  abs_sign j := by cases b <;> simp [direction_abs]
  windows j := by
    refine ⟨?_,neg_lt_neg (Real.log_lt_log (start_pos j) (endpoints j).2.1),?_⟩
    · linarith only [(extent j).2]
    · unfold Annular75.hi
      linarith only [(extent j).1]
  separated := fun {j k} hjk => neg_lt_neg (Real.log_lt_log (stop_pos k) (disjoint hjk))
  left j := by
    cases b <;> simp only [Annular75.Nominal.test,Bool.false_eq_true,if_false,if_true,neg_neg] <;>
      linarith only [unit,(H.signs j).2]
  right j := by
    cases b <;> simp only [Annular75.Nominal.test,Bool.false_eq_true,if_false,if_true,neg_neg] <;>
      linarith only [unit,(H.signs j).1]
  slope j h hh := by
    have he : Real.exp (-h) ∈ Icc (start j) (stop j) := by
      rw [← Real.exp_log (start_pos j),← Real.exp_log (stop_pos j)]
      constructor <;> apply Real.exp_le_exp.mpr <;> linarith only [hh.1,hh.2]
    rw [nominal_slope b (in_band he)]
    have hs := (H.slopes j he).trans_le (le_abs_self _)
    rw [abs_mul,direction_abs,one_mul] at hs
    exact unit.trans_lt hs

#print axioms Checks.windows
end
end RingChord

