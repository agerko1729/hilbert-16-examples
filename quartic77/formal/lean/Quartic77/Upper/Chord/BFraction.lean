import Quartic77.Flow.CCFraction
import Quartic77.Upper.Chord.BAngular
import Quartic77.Upper.Chord.BScalarBase

/-! # Extension of Flow.CCFraction down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
open Set
noncomputable section
set_option autoImplicit false

/-- C¹ estimates for the quotient defining the scalar ODE after
substitution of the actual and nominal inverse radii. -/
theorem estimate_fraction {N D r : FN₁} {x y u v : ℝ}
    (hn : Twin fine (G^56) N (r true x) (r false y))
    (hd : Twin fine (G^29) D (r true x) (r false y))
    (hp : 1/10^4041 ≤ D true (r true x)) (hp' : 1/10^4041 ≤ D false (r false y))
    (hr : HasDerivAt (r true) u x) (hr' : HasDerivAt (r false) v y)
    (hu : PairBound broad (10^4041) u v) :
    Twin broad (G^90) (fun b z => N b (r b z) / D b (r b z)) x y := by
  have hh : 0 < (1/10^4041:ℝ) := by norm_num
  have h₁ := ((hn.left.hasDerivAt.div hd.left.hasDerivAt (hh.trans_le hp).ne').comp x hr)
  have h₂ := ((hn.right.hasDerivAt.div hd.right.hasDerivAt (hh.trans_le hp').ne').comp y hr')
  have hi := inverse_pair hd.val hp hp'
  have n₀ := hn.val.enlarge fine_le_broad
  have n₁ := hn.der.enlarge fine_le_broad
  have d₀ := hd.val.enlarge fine_le_broad
  have d₁ := hd.der.enlarge fine_le_broad
  refine Cap75.Twin.of_der h₁ h₂ ?_ ?_
  · refine (n₀.mul hi).mono broad_nonneg ?_
    calc
      _ = (2*10^4041)*G^56 := by ring
      _ ≤ G^57 := G_step (le_trans (by norm_num) (G_ge 4042 (by decide))) _
      _ ≤ _ := G_mono (by decide)
  · rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_two, pow_two]
    refine ((((n₁.mul d₀).sub (n₀.mul d₁)).mul (hi.mul hi)).mul hu).mono broad_nonneg ?_
    calc
      _ = (32*10^12123)*G^85 := by ring
      _ ≤ G^86 := G_step (le_trans (by norm_num) (G_ge 12125 (by decide))) _
      _ ≤ _ := G_mono (by decide)

private lemma broad_small : G^90 * broad ≤ 1/G^50 := by
  unfold broad
  rw [← mul_assoc,← pow_add]
  exact suppressed (by decide)

theorem scalar_bounds {f : FN}
    (hs : ∀ b s h, h ∈ Scalar.strip → ContDiffAt ℝ 1 (Function.uncurry (f b)) (s,h))
    (ht : ∀ s x y, x ∈ Scalar.strip → y ∈ Scalar.strip → |x-y| ≤ tiny →
      Twin broad (G^90) (fun b => f b s) x y) : Scalar.Bounds f := by
  have hd (s h : ℝ) (hh : h ∈ Scalar.strip) := ht s h h hh hh (by simpa using tiny_pos.le)
  refine ⟨hs,?_,?_,?_,?_⟩
  · intro b s h hh
    cases b
    · exact (hd s h hh).val.right
    · exact (hd s h hh).val.left
  · intro b s h hh
    cases b
    · exact (hd s h hh).der.right
    · exact (hd s h hh).der.left
  · exact fun s x y hx hy hxy => (ht s x y hx hy hxy).val.close.trans broad_small
  · exact fun s x y hx hy hxy => (ht s x y hx hy hxy).der.close.trans broad_small

end
end Center77.Wider
