import Quartic77.Upper.Chord.ArcPoint

/-! # Error transfer to slightly perturbed conic values and wall contact -/
namespace Low77.Arc
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Turn
noncomputable section
variable {z w u v p F a e : ℝ}

theorem transfer (h : Good F) (hz : 1/25 ≤ z) (hw : 1/25 ≤ w) (hp : |p| ≤ 2)
    (hi : |p-kAt F z| ≤ a) (he : |w-z| ≤ e) (hs : e ≤ 1/10^6) :
    |p-kAt F w| ≤ 2*a+300000*e := by
  let f := fun x : ℝ => z + (x+1)*((w-z)/2)
  let g := fun _ : ℝ => p
  have h₁ (t : ℝ) : HasDerivAt f ((w-z)/2) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).add_const 1).mul_const ((w-z)/2)).const_add z
  have h₂ (t : ℝ) : HasDerivAt g 0 t := hasDerivAt_const _ _
  have hl (t : ℝ) (ht : t ∈ unit) : 1/25 ≤ f t := by
    unfold f
    have ha := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-t by linarith only [ht.2])
    have hb := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+t by linarith only [ht.1])
    linarith only [ha,hb]
  have hh : Transport f g 1 (3000*e) := by
    refine ⟨(fun t _ => (h₁ t).differentiableAt),(fun t _ => (h₂ t).differentiableAt),hl,?_,?_⟩
    · intro t ht
      rw [(h₁ t).deriv,Nat.cast_one]
      linarith only [hl t ht,(abs_le.mp he).1,hs]
    · intro x _
      rw [(h₁ x).deriv,(h₂ x).deriv,mul_zero,zero_add,abs_mul,abs_div,abs_mul]
      dsimp only [g]
      have hq := mul_le_mul hp he (abs_nonneg _) (by norm_num)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 2789)]
      linarith only [hq,(abs_nonneg _).trans he]
  have h₃ : f (-1)=z := by unfold f;ring
  have h₄ : f 1=w := by unfold f;ring
  have hj := hh.propagate h (a:=a) (by rw [h₃];exact hi) (t:=1) ⟨by norm_num,le_rfl⟩
  rw [h₄,pow_one] at hj
  unfold g at hj
  linarith only [hj]

theorem pressure_at (h : Good F) (j : Bool) : kAt F (Q (x j F)) = K (x j F) := by
  rw [kAt_eq h,←h.weight_at j,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (h.pos j).1 _).ne']

theorem left_rate (h : Good F) (hq : 0 < Q u) (hle : u ≤ v) (hv : v ≤ 0) :
    v-u ≤ (K v-kAt F (Q v))-(K u-kAt F (Q u)) := by
  have he : v^2 ≤ u^2 := by nlinarith only [hle,hv]
  have hm : Q u ≤ Q v := by rw [Q_eq,Q_eq]; linarith only [he]
  have ht := kAt_anti h hq hm
  rw [K_eq v,K_eq u]
  have ha := mul_le_mul_of_nonneg_left he Contact.a_pos.le
  have hb := mul_le_mul_of_nonneg_right (show 1 ≤ 2*Contact.b by linarith only [b_range.1])
    (sub_nonneg.mpr hle)
  linarith only [ha,hb,ht]

theorem left_error (h : Good F) (hu : u ≤ 0) (hq : 0 < Q u)
    (hr : |K u-kAt F (Q u)| ≤ e) : |u-x false F| ≤ e := by
  rcases le_total u (x false F) with ht|ht
  · have ha := left_rate h hq ht h.left.le
    rw [pressure_at h] at ha
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith only [ha,(abs_le.mp hr).1]
  · have ha := left_rate h (h.pos false).1 ht hu
    rw [pressure_at h] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith only [ha,(abs_le.mp hr).2]

end
end Low77.Arc
