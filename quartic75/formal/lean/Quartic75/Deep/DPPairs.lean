import Quartic75.Deep.DPEvidence
import Quartic75.Deep.DPAnchor

/-! # The deep chord bracket from two certified endpoints -/

namespace DeepChord.Cert
noncomputable section
set_option autoImplicit false

def Pair1.bracket (a : P10.Evidence) (b : P11.Evidence) : Bracket where
  lo := ell P10.r0
  hi := ell P11.r0
  sign := 1
  abs_sign := by norm_num
  ordered := Pair1.order
  good := fun _ ht => a.anchor.window b.anchor ht
  width := Pair1.width
  neg := by
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by simpa only [Int.cast_one] using b.signed

end
end DeepChord.Cert

