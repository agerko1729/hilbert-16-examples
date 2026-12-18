import Quartic77.Model.Frames

/-! # Ten ordered windows for the two clipped families -/
namespace Quartic77.Chord
open Tangency Set
noncomputable section

def firstNine (j : Fin 9) : Frame where
  short := true
  base := innerWindow j
  tests := inner_tests j range_dm.dl
  lo := (inner_domain j).1
  hi := (inner_domain j).2
  fits := by
    have hw := (inner_tests j range_dm.dl).width.le
    rcases inner_tolerance j ⟨hw,le_rfl⟩ with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨.first,rfl,by convert h1 using 1; norm_num [Size.H,Size.X,Size.n],h2⟩
    · exact ⟨.middle,rfl,by convert h1 using 1; norm_num [Size.H,Size.X,Size.n],h2⟩
    · exact ⟨.last,rfl,by convert h1 using 1; norm_num [Size.H,Size.X,Size.n],h2⟩

def tenth : Frame where
  short := false
  base := outerWindow
  tests := outer_tests range_dm
  lo := by rw [outer_endpoints.1];norm_num
  hi := by rw [outer_endpoints.2.1];norm_num
  fits := ⟨.large,rfl,by rw [outer_endpoints.2.1];norm_num [Size.H,Size.X,Size.n],
    outer_endpoints.2.2.2⟩

def ten (j : Fin 10) := if h : j.val < 9 then firstNine ⟨j.val,h⟩ else tenth

theorem orderedNine {j k : Fin 9} (h : j < k) :
    (firstNine j).window.right < (firstNine k).window.left :=
  energy_lt true ((firstNine j).positive.trans (firstNine j).tests.width) (inner_separated h)

theorem beforeTenth (j : Fin 9) : (firstNine j).window.right < tenth.window.left := calc
  _ < energy true 4 := energy_lt true ((firstNine j).positive.trans (firstNine j).tests.width)
    (firstNine j).hi
  _ < energy false (1/25) := by norm_num [energy,speed]
  _ < _ := energy_lt false (by norm_num) tenth.lo

theorem orderedTen {j k : Fin 10} (h : j < k) :
    (ten j).window.right < (ten k).window.left := by
  have hj : j.val < 9 := by omega
  by_cases hk : k.val < 9
  · rw [ten,ten,dif_pos hj,dif_pos hk]
    exact orderedNine (show (⟨j.val,hj⟩ : Fin 9) < ⟨k.val,hk⟩ from h)
  · rw [ten,ten,dif_pos hj,dif_neg hk]
    exact beforeTenth _

theorem ten_disjoint {j k : Fin 10} (h : j ≠ k) :
    Disjoint (ten j).window.inside (ten k).window.inside := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne h with ha|ha
  · linarith only [hx.2,hy.1,orderedTen ha]
  · linarith only [hy.2,hx.1,orderedTen ha]

end
end Quartic77.Chord
