import Quartic75.Exterior.EAAngular
import Quartic75.Exterior.EAScalarBase

namespace Annular75
open Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 520

/-- C¹ estimates for the quotient defining the scalar ODE after
substitution of the actual and nominal inverse radii. -/
theorem estimate_fraction {N D r : FN₁} {x y u v : ℝ}
    (hn : Twin fine (G^56) N (r true x) (r false y))
    (hd : Twin fine (G^29) D (r true x) (r false y))
    (hp : 1/10^8 ≤ D true (r true x)) (hp' : 1/10^8 ≤ D false (r false y))
    (hr : HasDerivAt (r true) u x) (hr' : HasDerivAt (r false) v y)
    (hu : PairBound broad (10^8) u v) :
    Twin broad (G^90) (fun b z => N b (r b z) / D b (r b z)) x y := by
  have hh : 0 < (1/10^8:ℝ) := by norm_num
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
      _ = (2*10^8)*G^56 := by ring
      _ ≤ G^57 := G_step (le_trans (by norm_num) (G_ge 9 (by decide))) _
      _ ≤ _ := G_mono (by decide)
  · rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_two, pow_two]
    refine ((((n₁.mul d₀).sub (n₀.mul d₁)).mul (hi.mul hi)).mul hu).mono broad_nonneg ?_
    calc
      _ = (32*10^24)*G^85 := by ring
      _ ≤ G^86 := G_step (le_trans (by norm_num) (G_ge 26 (by decide))) _
      _ ≤ _ := G_mono (by decide)

private lemma broad_small : G^90 * broad ≤ 1/G^50 := by
  unfold broad
  rw [← mul_assoc,← pow_add]
  exact suppressed (by decide)

theorem scalar_bounds {j : Bool} {f : FN}
    (hs : ∀ b s h, h ∈ Scalar.strip j → ContDiffAt ℝ 1 (Function.uncurry (f b)) (s,h))
    (ht : ∀ s x y, x ∈ Scalar.strip j → y ∈ Scalar.strip j → |x-y| ≤ tiny →
      Twin broad (G^90) (fun b => f b s) x y) : Scalar.Bounds j f := by
  have hd (s h : ℝ) (hh : h ∈ Scalar.strip j) := ht s h h hh hh (by simpa using tiny_pos.le)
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
end Annular75
