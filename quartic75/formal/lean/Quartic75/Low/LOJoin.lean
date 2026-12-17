import Quartic75.Deep.DPCount

/-! # Concatenating ordered windows of the same two returns -/

namespace Center75.WindowData
noncomputable section
set_option autoImplicit false

def append {m n : ℕ} (U : WindowData m) (V : WindowData n)
    (h : ∀ i j, U.hi i < V.lo j) : WindowData (m+n) where
  lo := Fin.append U.lo V.lo
  hi := Fin.append U.hi V.hi
  sign := Fin.append U.sign V.sign
  abs_sign := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.abs_sign i
    | right i => simpa only [Fin.append_right] using V.abs_sign i
  windows := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.windows i
    | right i => simpa only [Fin.append_right] using V.windows i
  left := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.left i
    | right i => simpa only [Fin.append_right] using V.left i
  right := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.right i
    | right i => simpa only [Fin.append_right] using V.right i
  slope := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.slope i
    | right i => simpa only [Fin.append_right] using V.slope i
  separated := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [Fin.append_left] using U.separated (show i < j from hij)
      | right j =>
        simpa only [Fin.append_left,Fin.append_right] using h i j
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        change m+i.val < j.val at hij
        omega
      | right j =>
        have h' : i < j := Nat.lt_of_add_lt_add_left hij
        simpa only [Fin.append_right] using V.separated h'

end
end Center75.WindowData

