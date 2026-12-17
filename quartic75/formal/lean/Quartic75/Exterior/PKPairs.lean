import Quartic75.Exterior.PKLabel
import Quartic75.Exterior.PKEvidence
import Quartic75.Exterior.PKLaunchData

/-! # Signed peak windows on either side of the ellipse -/
namespace PKChord
open Set
noncomputable section
set_option autoImplicit false

structure Analysis : Prop where
  curvature : Curvature
  extend : ∀ {l a r s t u d x}, Anchor l a r s t u d → |l-x| ≤ 1/10^50 → Good x

theorem Analysis.span (W : Analysis) {l a r s t u d x : ℝ} {tier : Fin 4}
    (P : Anchor l a r s t u d) (hw : x-l ≤ widthMax tier) : ∀ k ∈ Icc l x, Good k := by
  intro k hk
  apply W.extend P
  have hb : widthMax tier ≤ 1/10^50 := by fin_cases tier <;> norm_num [widthMax]
  rw [abs_of_nonpos (sub_nonpos.mpr hk.1)]
  linarith only [hw,hk.2,hb]

namespace Cert

def Pair0.bracket (W : Analysis) (a : P00.Evidence) (b : P01.Evidence) : Bracket true where
  lo := ell P00.b0
  hi := ell P01.b0
  sign := 1
  tier := 0
  abs_sign := by norm_num
  ordered := Pair0.order
  good := W.span (tier:=0) a.anchor Pair0.width
  mem_lo := P00.mem.1
  mem_hi := P01.mem.1
  width := Pair0.width
  neg := by
    change 1*N true (ell P00.b0) < -(1/10^66)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^66 < 1*N true (ell P01.b0)
    simpa only [Int.cast_one] using b.signed

def Pair1.bracket (W : Analysis) (a : P10.Evidence) (b : P11.Evidence) : Bracket false where
  lo := ell P10.b0
  hi := ell P11.b0
  sign := (-1)
  tier := 0
  abs_sign := by norm_num
  ordered := Pair1.order
  good := W.span (tier:=0) a.anchor Pair1.width
  mem_lo := P10.mem.1
  mem_hi := P11.mem.1
  width := Pair1.width
  neg := by
    change (-1)*N false (ell P10.b0) < -(1/10^66)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^66 < (-1)*N false (ell P11.b0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

def Pair2.bracket (W : Analysis) (a : P20.Evidence) (b : P21.Evidence) : Bracket false where
  lo := ell P20.b0
  hi := ell P21.b0
  sign := 1
  tier := 0
  abs_sign := by norm_num
  ordered := Pair2.order
  good := W.span (tier:=0) a.anchor Pair2.width
  mem_lo := P20.mem.1
  mem_hi := P21.mem.1
  width := Pair2.width
  neg := by
    change 1*N false (ell P20.b0) < -(1/10^66)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^66 < 1*N false (ell P21.b0)
    simpa only [Int.cast_one] using b.signed

def Pair3.bracket (W : Analysis) (a : P30.Evidence) (b : P31.Evidence) : Bracket false where
  lo := ell P30.b0
  hi := ell P31.b0
  sign := (-1)
  tier := 0
  abs_sign := by norm_num
  ordered := Pair3.order
  good := W.span (tier:=0) a.anchor Pair3.width
  mem_lo := P30.mem.1
  mem_hi := P31.mem.1
  width := Pair3.width
  neg := by
    change (-1)*N false (ell P30.b0) < -(1/10^66)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^66 < (-1)*N false (ell P31.b0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

def Pair4.bracket (W : Analysis) (a : P40.Evidence) (b : P41.Evidence) : Bracket false where
  lo := ell P40.b0
  hi := ell P41.b0
  sign := 1
  tier := 1
  abs_sign := by norm_num
  ordered := Pair4.order
  good := W.span (tier:=1) a.anchor Pair4.width
  mem_lo := P40.mem.1
  mem_hi := P41.mem.1
  width := Pair4.width
  neg := by
    change 1*N false (ell P40.b0) < -(1/10^75)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^75 < 1*N false (ell P41.b0)
    simpa only [Int.cast_one] using b.signed

def Pair5.bracket (W : Analysis) (a : P50.Evidence) (b : P51.Evidence) : Bracket false where
  lo := ell P50.b0
  hi := ell P51.b0
  sign := (-1)
  tier := 2
  abs_sign := by norm_num
  ordered := Pair5.order
  good := W.span (tier:=2) a.anchor Pair5.width
  mem_lo := P50.mem.1
  mem_hi := P51.mem.1
  width := Pair5.width
  neg := by
    change (-1)*N false (ell P50.b0) < -(1/10^88)
    have h := a.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^88 < (-1)*N false (ell P51.b0)
    simpa only [Int.cast_neg,Int.cast_one] using b.signed

def Pair6.bracket (W : Analysis) (a : P60.Evidence) (b : P61.Evidence) : Bracket false where
  lo := ell P60.b0
  hi := ell P61.b0
  sign := 1
  tier := 3
  abs_sign := by norm_num
  ordered := Pair6.order
  good := W.span (tier:=3) a.anchor Pair6.width
  mem_lo := P60.mem.1
  mem_hi := P61.mem.1
  width := Pair6.width
  neg := by
    change 1*N false (ell P60.b0) < -(1/10^126)
    have h := a.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^126 < 1*N false (ell P61.b0)
    simpa only [Int.cast_one] using b.signed

end Cert
end
end PKChord

