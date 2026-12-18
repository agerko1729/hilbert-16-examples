import Quartic77.Upper.Full.Lower
import Quartic77.Upper.Full.Bridge
import Quartic77.Upper.Full.Continue

namespace Full77.Upper
open CertReal Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 620
variable {w h : ℝ}

theorem period_error {T : Tree} {k l : Label} {δ C : ℝ}
    (hw : Interior k w) (he : Checked T l w δ) (hc : 0 ≤ C)
    (hb : ∀ P, T.Has P → ∀ j∈span, |scoreDiff P k j w| ≤ C) :
    |value T k w-Full77.period (H w)| ≤ 2000*C := by
  have hh (P : Box) (hp : T.Has P) : |arc (scoreDiff P k) (-1) 1 w| ≤ C*2 := by
    have hs : |arc (scoreDiff P k) (-1) 1 w| ≤ C*|(1:ℝ)-(-1)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun j => scoreDiff P k j w)
        (a:=(-1:ℝ)) (b:=1) (C:=C) (fun t ht => by
          rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
          exact hb P hp t ⟨ht.1.le,ht.2⟩)
    exact hs.trans_eq (by norm_num)
  have hN : (T.size:ℝ) ≤ 1000 := by exact_mod_cast he.count
  linarith only [hw.error he hh,mul_le_mul_of_nonneg_right hN hc]

theorem curve_lower (hl : 1 ≤ w) (hu : w ≤ 10^28) :
    w^10/10^322 < Rescale.curve w := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := Real.sq_sqrt hp.le
  have h₂ : Real.sqrt w ≤ 10^14 := by nlinarith only [h₁,hu]
  have he := continued (Real.one_le_sqrt.mpr hl) h₂
  rw [show (Real.sqrt w)^20=((Real.sqrt w)^2)^10 by ring,h₁] at he
  unfold Rescale.curve
  exact he.trans_eq (by ring)

theorem bridge_positive (hw : w∈bridge) : 1/10^330 < period (H w) := by
  have hi := bridge_interior hw
  have hg := bridge_checked hw
  have he : |value Tab.tree Tab.label.real w-Full77.period (H w)| ≤ 2000*(w^10/10^330) :=
    period_error (k:=shifted) hi hg (by positivity) (fun _ hp _ hj => bridge_error hw hp hj)
  rw [curve_value] at he
  have hc := curve_lower hw.1 (hw.2.trans (by norm_num))
  linarith only [(abs_le.mp he).2,hc,one_le_pow₀ hw.1 (n:=10)]

theorem nominal_bridge (hl : 1/10^32 ≤ h) (hu : h ≤ 1/10^22) :
    1/10^330 < Scalar.nominal F h := by
  rw [nominal_eq ⟨lt_of_lt_of_le (by positivity) hl,by constructor <;> linarith only [hl,hu]⟩]
  have hw : 10^32*h ∈ bridge := by constructor <;> linarith only [hl,hu]
  simpa only [H_eq,mul_div_cancel_left₀ _ (by norm_num : (10:ℝ)^32 ≠ 0)] using bridge_positive hw

#print axioms nominal_bridge
end
end Full77.Upper
