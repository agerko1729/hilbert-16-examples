import Quartic77.Exterior.PKLabel
import Quartic77.Exterior.PKRow00
import Quartic77.Exterior.PKRow01
import Quartic77.Exterior.PKRow10
import Quartic77.Exterior.PKRow11
import Quartic77.Exterior.PKRow20
import Quartic77.Exterior.PKRow21
import Quartic77.Exterior.PKRow30
import Quartic77.Exterior.PKRow31
import Quartic77.Exterior.PKRow40
import Quartic77.Exterior.PKRow41
import Quartic77.Exterior.PKRow50
import Quartic77.Exterior.PKRow51

/-! # Matching certified integral values to peak-period windows -/
namespace PK77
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


set_option maxRecDepth 16384

namespace Pair0
theorem order : ell P00.b0 < ell P01.b0 := ell_order P00.ht (by decide +kernel)
theorem width : ell P01.b0 - ell P00.b0 ≤ 4/10^67 :=
  ell_narrow P00.ht P01.ht (by decide +kernel) (by decide +kernel)

def bracket : Bracket true where
  lo := ell P00.b0
  hi := ell P01.b0
  sign := 1
  tier := 0
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=0) P00.evidence.anchor width
  mem_lo := P00.mem.1
  mem_hi := P01.mem.1
  width := width
  neg := by
    change 1*N true (ell P00.b0) < -(1/10^82)
    have h := P00.evidence.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^82 < 1*N true (ell P01.b0)
    simpa only [Int.cast_one] using P01.evidence.signed

end Pair0

namespace Pair1
theorem order : ell P10.b0 < ell P11.b0 := ell_order P10.ht (by decide +kernel)
theorem width : ell P11.b0 - ell P10.b0 ≤ 4/10^67 :=
  ell_narrow P10.ht P11.ht (by decide +kernel) (by decide +kernel)

def bracket : Bracket false where
  lo := ell P10.b0
  hi := ell P11.b0
  sign := (-1)
  tier := 0
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=0) P10.evidence.anchor width
  mem_lo := P10.mem.1
  mem_hi := P11.mem.1
  width := width
  neg := by
    change (-1)*N false (ell P10.b0) < -(1/10^82)
    have h := P10.evidence.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^82 < (-1)*N false (ell P11.b0)
    simpa only [Int.cast_neg,Int.cast_one] using P11.evidence.signed

end Pair1

namespace Pair2
theorem order : ell P20.b0 < ell P21.b0 := ell_order P20.ht (by decide +kernel)
theorem width : ell P21.b0 - ell P20.b0 ≤ 4/10^67 :=
  ell_narrow P20.ht P21.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P21.b0 < ell P10.b0 := ell_order P21.ht (by decide +kernel)

def bracket : Bracket false where
  lo := ell P20.b0
  hi := ell P21.b0
  sign := 1
  tier := 0
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=0) P20.evidence.anchor width
  mem_lo := P20.mem.1
  mem_hi := P21.mem.1
  width := width
  neg := by
    change 1*N false (ell P20.b0) < -(1/10^82)
    have h := P20.evidence.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^82 < 1*N false (ell P21.b0)
    simpa only [Int.cast_one] using P21.evidence.signed

end Pair2

namespace Pair3
theorem order : ell P30.b0 < ell P31.b0 := ell_order P30.ht (by decide +kernel)
theorem width : ell P31.b0 - ell P30.b0 ≤ 4/10^68 :=
  ell_narrow P30.ht P31.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P31.b0 < ell P20.b0 := ell_order P31.ht (by decide +kernel)

def bracket : Bracket false where
  lo := ell P30.b0
  hi := ell P31.b0
  sign := (-1)
  tier := 1
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=1) P30.evidence.anchor width
  mem_lo := P30.mem.1
  mem_hi := P31.mem.1
  width := width
  neg := by
    change (-1)*N false (ell P30.b0) < -(1/10^92)
    have h := P30.evidence.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^92 < (-1)*N false (ell P31.b0)
    simpa only [Int.cast_neg,Int.cast_one] using P31.evidence.signed

end Pair3

namespace Pair4
theorem order : ell P40.b0 < ell P41.b0 := ell_order P40.ht (by decide +kernel)
theorem width : ell P41.b0 - ell P40.b0 ≤ 4/10^72 :=
  ell_narrow P40.ht P41.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P41.b0 < ell P30.b0 := ell_order P41.ht (by decide +kernel)

def bracket : Bracket false where
  lo := ell P40.b0
  hi := ell P41.b0
  sign := 1
  tier := 2
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=2) P40.evidence.anchor width
  mem_lo := P40.mem.1
  mem_hi := P41.mem.1
  width := width
  neg := by
    change 1*N false (ell P40.b0) < -(1/10^106)
    have h := P40.evidence.signed
    simp only [Int.cast_neg,Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^106 < 1*N false (ell P41.b0)
    simpa only [Int.cast_one] using P41.evidence.signed

end Pair4

namespace Pair5
theorem order : ell P50.b0 < ell P51.b0 := ell_order P50.ht (by decide +kernel)
theorem width : ell P51.b0 - ell P50.b0 ≤ 4/10^104 :=
  ell_narrow P50.ht P51.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P51.b0 < ell P40.b0 := ell_order P51.ht (by decide +kernel)

def bracket : Bracket false where
  lo := ell P50.b0
  hi := ell P51.b0
  sign := (-1)
  tier := 3
  abs_sign := by norm_num
  ordered := order
  good := span (tier:=3) P50.evidence.anchor width
  mem_lo := P50.mem.1
  mem_hi := P51.mem.1
  width := width
  neg := by
    change (-1)*N false (ell P50.b0) < -(1/10^171)
    have h := P50.evidence.signed
    simp only [Int.cast_one] at h
    linarith only [h]
  pos := by
    change 1/10^171 < (-1)*N false (ell P51.b0)
    simpa only [Int.cast_neg,Int.cast_one] using P51.evidence.signed

end Pair5
end Cert

def brackets : Fin 5 → Bracket false :=
  ![Cert.Pair1.bracket, Cert.Pair2.bracket, Cert.Pair3.bracket, Cert.Pair4.bracket, Cert.Pair5.bracket]

theorem separated : ∀ {i k}, i < k → (brackets k).hi < (brackets i).lo := by
  apply separated_of_adjacent
  intro k
  fin_cases k
  · exact Cert.Pair2.prev
  · exact Cert.Pair3.prev
  · exact Cert.Pair4.prev
  · exact Cert.Pair5.prev

def lower : Peak77.WindowData false 5 := windows curvature brackets separated

theorem lower_hi (i : Fin 5) : lower.hi i < 1/10 := by
  rw [show (1:ℝ)/10 = 10/100 by norm_num]
  fin_cases i
  · exact Cert.P10.mem.2
  · exact Cert.P20.mem.2
  · exact Cert.P30.mem.2
  · exact Cert.P40.mem.2
  · exact Cert.P50.mem.2

def upper : Peak77.WindowData true 1 :=
  windows curvature (fun _ => Cert.Pair0.bracket) (by intro i k hik; omega)

end
end PK77
