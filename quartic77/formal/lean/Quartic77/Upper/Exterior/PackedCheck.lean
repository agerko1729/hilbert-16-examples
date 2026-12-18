import Quartic77.Upper.Exterior.PackedPoly

/-!
# A single bit mask bounds a polynomial on a square

Each row of the polynomial is padded to the fixed stride. The
digit argument works whether or not the leading coefficients vanish.
-/
namespace Quartic77.Packed
open MidChord.Poly (P wt atZ)
set_option autoImplicit false

variable {b n t : ℕ}

private theorem row (ht : 0 < t) (hb : 2*t ≤ radix b)
    (x : ℤ) (r : P) (m : ℕ) (hn : r.length ≤ m)
    (hw : wt r+t < (radix b:ℤ))
    (h : Mask b (n+m) t (atZ r (radix b)+(radix b:ℤ)^m*x)) :
    wt r ≤ ((m*t:ℕ):ℤ) ∧ Mask b n t x := by
  induction m generalizing r with
  | zero =>
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    simpa [atZ,wt] using h
  | succ m ih =>
    cases r with
    | nil =>
      have hm : Mask b ((n+m)+1) t (0+radix b*(atZ [] (radix b)+(radix b:ℤ)^m*x)) := by
        simpa [atZ,add_assoc,pow_succ',mul_assoc] using h
      have hx := (Mask.next ht hb (by simpa [wt] using hw) hm).2
      exact ⟨by simp [wt],(ih [] (by simp) hw hx).2⟩
    | cons c r =>
      rw [wt,Int.natCast_natAbs] at hw ⊢
      have hw' := MidChord.Poly.wt_nn r
      have hc := abs_nonneg c
      have hm : Mask b ((n+m)+1) t
          (c+radix b*(atZ r (radix b)+(radix b:ℤ)^m*x)) := by
        simpa [atZ,add_assoc,pow_succ',mul_assoc,mul_add] using h
      obtain ⟨hh,hx⟩ := Mask.next ht hb (by omega) hm
      obtain ⟨hr,hx⟩ := ih r (by simpa using hn) (by omega) hx
      rw [Nat.succ_mul,Nat.cast_add]
      exact ⟨by omega,hx⟩

theorem decode {d : ℕ} (ht : 0 < t) (hb : 2*t ≤ radix b) (p : Poly)
    (hd : width p < d) (hw : mass p + t < (radix b:ℤ)) (hl : p.length ≤ n)
    (h : Mask b (d*n) t (pack p ((radix b:ℤ)^d) (radix b))) :
    mass p ≤ ↑((d*n)*t:ℕ) := by
  induction p generalizing n with
  | nil => exact Nat.cast_nonneg _
  | cons c p ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [pack,Nat.mul_succ] at h
      rw [width] at hd
      rw [mass] at hw ⊢
      have hp := mass_nn p
      have hc := MidChord.Poly.wt_nn c
      obtain ⟨hr,hx⟩ := row ht hb _ c d (by omega) (by omega) h
      have hy := ih (by omega) (by omega) (by simpa using hl) hx
      rw [Nat.mul_succ,add_mul,Nat.cast_add]
      omega

end Quartic77.Packed
