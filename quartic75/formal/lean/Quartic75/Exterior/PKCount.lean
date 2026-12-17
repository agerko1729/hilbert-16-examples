import Quartic75.Exterior.PKPairs

/-! # Combining seven peak windows with the two central components -/
namespace PKChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {n : ℕ}

theorem separated_of_adjacent (b : Fin (n+1) → Bracket j)
    (hs : ∀ k : Fin n, (b k.succ).hi < (b k.castSucc).lo) :
    ∀ {i k}, i < k → (b k).hi < (b i).lo := by
  intro i k
  induction k using Fin.induction with
  | zero => exact fun hik => (Fin.not_lt_zero _ hik).elim
  | succ k ih =>
    intro hik
    have hik' : i ≤ k.castSucc := Nat.le_of_lt_succ hik
    rcases lt_or_eq_of_le hik' with hik' | rfl
    · exact (hs k).trans ((b k.castSucc).ordered.trans (ih hik'))
    · exact hs k

namespace Cert

structure AllEvidence : Prop where
  p00 : P00.Evidence
  p01 : P01.Evidence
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
  p60 : P60.Evidence
  p61 : P61.Evidence

namespace AllEvidence
variable (e : AllEvidence) (W : Analysis)

def brackets : Fin 6 → Bracket false :=
  ![Pair1.bracket W e.p10 e.p11,Pair2.bracket W e.p20 e.p21,Pair3.bracket W e.p30 e.p31,
    Pair4.bracket W e.p40 e.p41,Pair5.bracket W e.p50 e.p51,Pair6.bracket W e.p60 e.p61]

theorem separated :
    ∀ {i k}, i < k → (e.brackets W k).hi < (e.brackets W i).lo := by
  apply separated_of_adjacent
  intro k
  fin_cases k
  · exact Pair2.prev
  · exact Pair3.prev
  · exact Pair4.prev
  · exact Pair5.prev
  · exact Pair6.prev

def lower : Peak75.WindowData false 6 := windows W.curvature (e.brackets W) (e.separated W)
def upper : Peak75.WindowData true 1 :=
  windows W.curvature (fun _ => Pair0.bracket W e.p00 e.p01) (by intro i k hik; omega)

theorem lower_small (i : Fin 6) : (e.lower W).hi i < 15/100 := by
  fin_cases i
  · exact P10.mem.2
  · exact P20.mem.2
  · exact P30.mem.2
  · exact P40.mem.2
  · exact P50.mem.2
  · exact P60.mem.2

end AllEvidence
end Cert

theorem fifty_one_images_of_evidence (V : Center75.WindowData 11) (W : Analysis) (e : Cert.AllEvidence) :
    ∃ v : Peak75.Index 6 1 → Set Plane, Function.Injective v ∧
      ∀ i, Peak75.Image V (e.lower W) (e.upper W) i (v i) :=
  Peak75.images_of_windows V (e.lower W) (e.upper W)

theorem fifty_one_of_evidence (V : Center75.WindowData 11) (W : Analysis) (e : Cert.AllEvidence) :
    (51 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Peak75.count_of_windows V (e.lower W) (e.upper W)

#print axioms fifty_one_images_of_evidence
#print axioms fifty_one_of_evidence
end
end PKChord

