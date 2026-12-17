import Quartic75.Low.RCParam
import Quartic75.Low.RCIntegral

/-! # Joining signed integrals and propagating endpoint error -/
namespace EllipseRef

set_option autoImplicit false
open MeasureTheory

structure Chain (a c r : Box) (n : ℕ) (i j x y z : ℤ) : Prop where
  enclose : ∀ {α C R : ℝ}, Within a α → Within c C → Within r R →
    ∀ (b : ℕ), b+n ≤ 6 → |(x:ℝ)-FF α C R ((i:ℝ)/32)| ≤ 202*(b:ℝ)*budget →
    |(y:ℝ)-FF α C R ((j:ℝ)/32)| ≤ 202*(↑(b+n):ℝ)*budget ∧
    |(z:ℝ)-32*(∫ t in ((i:ℝ)/32)..((j:ℝ)/32), FF α C R t)| ≤ 32*(n:ℝ)*1212*budget

variable {a c r : Box} {n : ℕ} {i j k x y z : ℤ}

theorem Chain.begin (a c r : Box) (i x : ℤ) : Chain a c r 0 i i x x 0 := by
  constructor
  intro α C R ha hc hr b hsize hstart
  simp only [Nat.add_zero, Int.cast_zero, Nat.cast_zero, intervalIntegral.integral_same,
    mul_zero, zero_mul, sub_self, abs_zero, le_refl, and_true]
  exact hstart

theorem Chain.next (h : Chain a c r n i j x y z) {s : State} {p : Params}
    (htrace : Trace p s) (haccept : s.Accepted)
    (hparams : fitsB a c r j k p) (hjoin : |s.lo-y| ≤ budget) :
    Chain a c r (n+1) i k x s.hi (z+(k-j)*s.area) := by
  constructor
  intro α C R ha hc hr b hsize hstart
  obtain ⟨hprev,hacc⟩ := h.enclose ha hc hr b (by omega) hstart
  obtain ⟨hg,hf,hv⟩ := fits_real ha hc hr hparams
  obtain ⟨d,hd⟩ := htrace
  obtain ⟨f,g,he⟩ := run_inv hf d
  rw [hd] at he
  have hjoin' : |(s.lo:ℝ)-y| ≤ budget := by exact_mod_cast hjoin
  have hcost : |(s.lo:ℝ)-FF α C R ((j:ℝ)/32)| ≤ (1+202*(↑(b+n):ℝ))*budget :=
    ((abs_sub_le _ (y:ℝ) _).trans (add_le_add hjoin' hprev)).trans_eq (by ring)
  constructor
  · have ht := he.solve hv haccept hg 1 (by norm_num)
    rw [he.hi,T_hi] at ht
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    linarith only [ht,hcost,budget_nn]
  · have hm : (↑(b+n):ℝ) ≤ 5 := by exact_mod_cast (show b+n ≤ 5 by omega)
    have hval := he.integral hv haccept hg
    have hi := plus hacc hval
    rw [Int.cast_add,Int.cast_mul,Int.cast_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable ((i:ℝ)/32) ((j:ℝ)/32)) hg.integrable,
      Nat.cast_add,Nat.cast_one]
    calc
      _ = |((z:ℝ)-32*(∫ t in ((i:ℝ)/32)..((j:ℝ)/32), FF α C R t)) +
        (((k:ℝ)-j)*s.area-32*(∫ t in ((j:ℝ)/32)..((k:ℝ)/32), FF α C R t))| := by
          congr 1
          ring
      _ ≤ _ := by linarith only [hi,hcost,mul_le_mul_of_nonneg_right hm budget_nn]

#print axioms Chain.next
end EllipseRef
