import Quartic75.Late.LLLabel
import Quartic75.Late.LLPairs
import Quartic75.Center.WCTwentyFour

/-! # Counting cycles from any ordered list of late brackets -/

namespace LateChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {n : ℕ}

theorem separated_of_adjacent (b : Fin (n+1) → Bracket)
    (hs : ∀ k : Fin n, (b k.succ).hi < (b k.castSucc).lo) :
    ∀ {i j}, i < j → (b j).hi < (b i).lo := by
  intro i j
  induction j using Fin.induction with
  | zero => exact fun hij => (Fin.not_lt_zero _ hij).elim
  | succ j ih =>
    intro hij
    have hij' : i ≤ j.castSucc := Nat.le_of_lt_succ hij
    rcases lt_or_eq_of_le hij' with hij' | rfl
    · exact (hs j).trans ((b j.castSucc).ordered.trans (ih hij'))
    · exact hs j

theorem count (b : Fin (n+1) → Bracket)
    (hs : ∀ k : Fin n, (b k.succ).hi < (b k.castSucc).lo) :
    (↑(24+2*(n+1)) : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  count_of_brackets WideChord.bracket b (separated_of_adjacent b hs)

namespace Cert

structure AllEvidence : Prop where
  p10 : P10.Evidence
  p11 : P11.Evidence
  p20 : P20.Evidence
  p21 : P21.Evidence
  p30 : P30.Evidence
  p31 : P31.Evidence
  p40 : P40.Evidence
  p41 : P41.Evidence
  p50 : P50.Evidence
  p51 : P51.Evidence

namespace AllEvidence

def brackets (e : AllEvidence) : Fin 5 → Bracket :=
  ![Pair1.bracket e.p10 e.p11,Pair2.bracket e.p20 e.p21,Pair3.bracket e.p30 e.p31,
    Pair4.bracket e.p40 e.p41,Pair5.bracket e.p50 e.p51]

theorem separated (e : AllEvidence) :
    ∀ {i j}, i < j → (e.brackets j).hi < (e.brackets i).lo := by
  apply separated_of_adjacent
  intro k
  fin_cases k
  · exact Pair2.prev
  · exact Pair3.prev
  · exact Pair4.prev
  · exact Pair5.prev

def windows (e : AllEvidence) : Center75.WindowData 6 :=
  LateChord.windows WideChord.bracket e.brackets e.separated

end AllEvidence
end Cert

theorem thirty_four_images_of_evidence (e : Cert.AllEvidence) :
    ∃ w : Center75.Index 6 → Set Plane, Function.Injective w ∧
      ∀ i, Center75.Image e.windows i (w i) :=
  Center75.images_of_windows e.windows

theorem thirty_four_of_evidence (e : Cert.AllEvidence) :
    (34 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Center75.count_of_windows e.windows

#print axioms thirty_four_images_of_evidence
#print axioms thirty_four_of_evidence
end
end LateChord

