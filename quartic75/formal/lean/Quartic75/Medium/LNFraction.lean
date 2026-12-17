import Quartic75.Medium.LNAngularCtrl
import Quartic75.Medium.LNScalarBase

namespace Mid75
open Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 520

/-- C¹ estimates for the quotient defining the scalar ODE after
substitution of the actual and nominal inverse radii. -/
theorem estimate_fraction {N D r : FN₁} {x y u v : ℝ}
    (hn : Twin fine (10^300) N (r true x) (r false y))
    (hd : Twin fine (10^150) D (r true x) (r false y))
    (hp : 1/10^7 ≤ D true (r true x)) (hp' : 1/10^7 ≤ D false (r false y))
    (hr : HasDerivAt (r true) u x) (hr' : HasDerivAt (r false) v y)
    (hu : PairBound broad (10^7) u v) :
    Twin broad (10^500) (fun b z => N b (r b z) / D b (r b z)) x y := by
  have hh : 0 < (1/10^7:ℝ) := by norm_num
  have h₁ := ((hn.left.hasDerivAt.div hd.left.hasDerivAt (hh.trans_le hp).ne').comp x hr)
  have h₂ := ((hn.right.hasDerivAt.div hd.right.hasDerivAt (hh.trans_le hp').ne').comp y hr')
  have hi := inverse_pair hd.val hp hp'
  have n₀ := hn.val.enlarge fine_le_broad
  have n₁ := hn.der.enlarge fine_le_broad
  have d₀ := hd.val.enlarge fine_le_broad
  have d₁ := hd.der.enlarge fine_le_broad
  refine Twin.of_der h₁ h₂ ?_ ?_
  · exact (n₀.mul hi).mono broad_nonneg (by norm_num)
  · rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_two, pow_two]
    exact ((((n₁.mul d₀).sub (n₀.mul d₁)).mul (hi.mul hi)).mul hu).mono
      broad_nonneg (by norm_num)

private lemma broad_small : 10^500 * broad ≤ (1/10:ℝ)^1000 := by
  have h := tiny_le 1900 (by decide)
  unfold broad
  rw [show 1900 = 900+1000 by rfl, pow_add, show 900 = 500+400 by rfl, pow_add] at h
  rw [one_div_pow, ← mul_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by
    have := (le_div_iff₀ (by positivity : 0 < (10:ℝ)^500 * 10^400 * 10^1000)).mp h
    simpa only [mul_assoc,mul_comm,mul_left_comm] using this)

theorem scalar_bounds {f : FN}
    (hs : ∀ b s h, h ∈ Scalar.strip → ContDiffAt ℝ 1 (Function.uncurry (f b)) (s,h))
    (ht : ∀ s x y, x ∈ Scalar.strip → y ∈ Scalar.strip → |x-y| ≤ tiny →
      Twin broad (10^500) (fun b => f b s) x y) : Scalar.Bounds f := by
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
end Mid75
