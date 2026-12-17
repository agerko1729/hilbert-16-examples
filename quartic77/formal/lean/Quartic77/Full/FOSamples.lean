import Quartic77.Full.FOModelNode
import Quartic77.Full.FOLevelBounds

/-! # Reduction to a finite set of sampled heights -/
namespace Full77.Table
set_option autoImplicit false

def Sample (T : Box) (L : Label) (n : ℕ) :=
  (T.turn (n:ℤ)).check ∧ (T.gauge (n:ℤ)).check ∧ (T.score L (n:ℤ)).check
  deriving Decidable

def Samples (T : Box) (L : Label) := ∀ n < 24, Sample T L n

def Anchors (T : Box) := ∀ n : ℕ, n < 24 → (T.anchor (n:ℤ)).check

theorem collect {R : ℕ → Prop}
    (h0 : R 0) (h1 : R 1) (h2 : R 2) (h3 : R 3) (h4 : R 4) (h5 : R 5)
    (h6 : R 6) (h7 : R 7) (h8 : R 8) (h9 : R 9) (h10 : R 10) (h11 : R 11)
    (h12 : R 12) (h13 : R 13) (h14 : R 14) (h15 : R 15) (h16 : R 16) (h17 : R 17)
    (h18 : R 18) (h19 : R 19) (h20 : R 20) (h21 : R 21) (h22 : R 22) (h23 : R 23) :
    ∀ n < 24, R n := by
  intro n hn
  interval_cases n <;> assumption

end Full77.Table
