import Quartic75.Late.LLEvidence

/-! # From signed endpoint certificates to logarithmic brackets -/

namespace LateChord.Cert
noncomputable section
set_option autoImplicit false

def Pair1.bracket (a : P10.Evidence) (b : P11.Evidence) : Bracket where
  lo := ell P10.r0
  hi := ell P11.r0
  sign := (-1)
  tier := 0
  abs_sign := by norm_num
  ordered := Pair1.order
  good := Pair1.good a.anchor
  width := Pair1.width
  neg := by
    change (-1)*N (ell P10.r0) < -(1/10^57)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^57 < (-1)*N (ell P11.r0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

def Pair2.bracket (a : P20.Evidence) (b : P21.Evidence) : Bracket where
  lo := ell P20.r0
  hi := ell P21.r0
  sign := 1
  tier := 0
  abs_sign := by norm_num
  ordered := Pair2.order
  good := Pair2.good a.anchor
  width := Pair2.width
  neg := by
    change 1*N (ell P20.r0) < -(1/10^57)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^57 < 1*N (ell P21.r0)
    simpa only [Int.cast_one] using b.signed

def Pair3.bracket (a : P30.Evidence) (b : P31.Evidence) : Bracket where
  lo := ell P30.r0
  hi := ell P31.r0
  sign := (-1)
  tier := 0
  abs_sign := by norm_num
  ordered := Pair3.order
  good := Pair3.good a.anchor
  width := Pair3.width
  neg := by
    change (-1)*N (ell P30.r0) < -(1/10^57)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^57 < (-1)*N (ell P31.r0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

def Pair4.bracket (a : P40.Evidence) (b : P41.Evidence) : Bracket where
  lo := ell P40.r0
  hi := ell P41.r0
  sign := 1
  tier := 1
  abs_sign := by norm_num
  ordered := Pair4.order
  good := Pair4.good a.anchor
  width := Pair4.width
  neg := by
    change 1*N (ell P40.r0) < -(1/10^70)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^70 < 1*N (ell P41.r0)
    simpa only [Int.cast_one] using b.signed

def Pair5.bracket (a : P50.Evidence) (b : P51.Evidence) : Bracket where
  lo := ell P50.r0
  hi := ell P51.r0
  sign := (-1)
  tier := 2
  abs_sign := by norm_num
  ordered := Pair5.order
  good := Pair5.good a.anchor
  width := Pair5.width
  neg := by
    change (-1)*N (ell P50.r0) < -(1/10^106)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^106 < (-1)*N (ell P51.r0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

end
end LateChord.Cert

