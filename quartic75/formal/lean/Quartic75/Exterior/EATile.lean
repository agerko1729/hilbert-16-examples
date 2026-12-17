import Quartic75.Exterior.EAData

/-! # The common rectangle for the two annular charts -/
namespace Annular75
noncomputable section
open Set
set_option autoImplicit false
variable {j : Bool} {w u : ℝ}

theorem tile_base (j : Bool) : tile j (1/100) 0 := by
  have h : 100/G ≤ 1/100 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 4 (by decide)])
  refine ⟨h,?_,by norm_num⟩
  exact h.trans (by norm_num [M])

theorem tile_open (h : tile j w u) : w ∈ Ioo 0 M := by
  have h' : 0 < 100/G := div_pos (by norm_num) G_pos
  exact ⟨h'.trans_le h.1,sub_pos.mp (h'.trans_le h.2.1)⟩

theorem tile_strip (h : tile j w u) : w ∈ Icc 0 M := Ioo_subset_Icc_self (tile_open h)

theorem coords (h : tile j w u) : |w| ≤ 1 ∧ |u| ≤ 1 := by
  rw [abs_of_pos (tile_open h).1]
  exact ⟨(tile_strip h).2.trans (by norm_num [M]),h.2.2⟩

end
end Annular75
