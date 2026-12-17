import Quartic75.Full.FOSamples
import Quartic75.Full.FOPackedInput

/-! # Reusing separately verified Kronecker encodings of the arc coefficients -/
namespace Full75.Table
open Packed
set_option autoImplicit false

structure Encoded where
  L : Cache
  Ld : Cache
  A : Cache
  Ad : Cache
  Fd : Cache

namespace Encoded
variable (E : Encoded) (P : Box) (T : Label)

structure Agrees : Prop where
  L : E.L = Cache.make P.L
  Ld : E.Ld = Cache.make (Level.dx P.L)
  A : E.A = Cache.make P.A
  Ad : E.Ad = Cache.make (Level.dx P.A)
  Fd : E.Fd = Cache.make (Level.dx P.F)

def turn (n : ℕ) := field.turn P.t P.i (E.L.node n) (E.Ld.node n)
def gauge (n : ℕ) := field.gauge P.t P.i (E.L.node n) (E.Ad.node n)
def score (n : ℕ) :=
  field.score P.t P.i (E.L.node n) (E.Ld.node n) (E.A.node n) (E.Ad.node n)
    (atZero T.b n) (Model.const n) (atZero T.V n)
    (atZero T.ρ n) (atZero T.β n) (E.Fd.node n)

def ok (n : ℕ) := (E.turn P n).check ∧ (E.gauge P n).check ∧ (E.score P T n).check
  deriving Decidable

theorem sample (h : E.Agrees P) {n : ℕ} (hk : E.ok P T n) : Sample P T n := by
  unfold ok turn gauge score at hk
  rw [Cache.node_eq h.L,Cache.node_eq h.Ld,Cache.node_eq h.A,
      Cache.node_eq h.Ad,Cache.node_eq h.Fd] at hk
  exact hk

theorem verify (h : E.Agrees P) (hk : ∀ n < 18, E.ok P T n) : Samples P T :=
  fun n hn => E.sample P T h (hk n hn)

end Encoded
end Full75.Table
