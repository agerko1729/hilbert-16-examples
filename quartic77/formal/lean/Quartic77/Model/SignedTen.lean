import Quartic77.Model.Ten
import Quartic77.Flow.Windows

/-! # The nominal input for the return-map estimates near tangency -/
namespace Quartic77.Chord

theorem signedTen :
    ∃ s : Center77.SignedWindows 10, ∀ i, (s.window i).right ≤ 1/10000 := by
  have he : 1/Center77.G ≤ 1/10^410 :=
    one_div_le_one_div_of_le (by positivity) (Center77.G_ge 410 (by decide))
  let s : Center77.SignedWindows 10 := {
    window := fun i => (ten i).window
    inside := by
      intro i x hx
      exact ⟨(ten i).range.1.trans_le hx.1,hx.2.trans_lt ((ten i).range.2.trans (by norm_num))⟩
    separate := fun _ _ h => ten_disjoint h
    signs := fun i => (ten i).signs
    left := fun i => he.trans_lt (ten i).left
    right := fun i => he.trans_lt (ten i).right
    simple := fun i _ h _ => he.trans_lt ((ten i).slope ⟨h.1.le,h.2.le⟩) }
  exact ⟨s,fun i => (ten i).range.2.le⟩

end Quartic77.Chord
