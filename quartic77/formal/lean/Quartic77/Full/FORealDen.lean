import Quartic77.Full.FORealMatch

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal
variable {f g : ℝ → ℝ} {w C D E G V : ℝ}

/-- Bound the reciprocal and the logarithmic derivative separately.
The latter adds under multiplication, even for the small factors in
the denominator at a tangent ray. -/
structure Den (C D : ℝ) (f : ℝ → ℝ) (w : ℝ) : Prop where
  diff : DifferentiableAt ℝ f w
  pos : 0 < f w
  val : 1 ≤ C*f w
  der : |deriv f w| ≤ D*f w

namespace Den
lemma nonneg (h : Den C D f w) : 0 ≤ C ∧ 0 ≤ D :=
  ⟨nonneg_of_mul_nonneg_left (zero_le_one.trans h.val) h.pos,
   nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.der) h.pos⟩

lemma mono (h : Den C D f w) (hc : C ≤ E) (hd : D ≤ G) : Den E G f w :=
  ⟨h.diff,h.pos,h.val.trans (mul_le_mul_of_nonneg_right hc h.pos.le),
   h.der.trans (mul_le_mul_of_nonneg_right hd h.pos.le)⟩

lemma of_bounds (hc : 0 < C) (hd : 0 ≤ D) (hf : DifferentiableAt ℝ f w)
    (hl : 1/C ≤ f w) (hu : |deriv f w| ≤ D/C) : Den C D f w := by
  refine ⟨hf, (one_div_pos.mpr hc).trans_le hl,?_,hu.trans ?_⟩
  · rw [mul_comm]; exact (div_le_iff₀ hc).mp hl
  · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hl hd

lemma mul (h : Den C D f w) (l : Den E G g w) :
    Den (C*E) (D+G) (fun z => f z*g z) w := by
  refine ⟨h.diff.mul l.diff,mul_pos h.pos l.pos,?_,?_⟩
  · linarith only [mul_le_mul h.val l.val zero_le_one (zero_le_one.trans h.val)]
  · rw [deriv_fun_mul h.diff l.diff]
    have ha := abs_add_le (deriv f w*g w) (f w*deriv g w)
    rw [abs_mul,abs_mul,abs_of_pos l.pos,abs_of_pos h.pos] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right h.der l.pos.le,mul_le_mul_of_nonneg_left l.der h.pos.le]

lemma bound (h : Den C D f w) (hg : DifferentiableAt ℝ g w) (he : Size V (fun z => f z*g z) w) :
    Size ((1+D)*C*V) g w := by
  have hv := he.val
  change |f w*g w| ≤ V at hv
  rw [abs_mul,abs_of_pos h.pos] at hv
  have hc := h.nonneg.1
  have hd := h.nonneg.2
  have hn : 0 ≤ V := (abs_nonneg _).trans he.val
  have h₁ : f w*|g w| ≤ (1+D)*V := hv.trans (by linarith only [mul_nonneg hd hn])
  have h₂ : f w*|deriv g w| ≤ (1+D)*V := by
    have hh := he.der
    rw [deriv_fun_mul h.diff hg] at hh
    have ha := abs_sub (deriv f w*g w+f w*deriv g w) (deriv f w*g w)
    rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos h.pos] at ha
    linarith only [ha,hh,mul_le_mul_of_nonneg_right h.der (abs_nonneg (g w)),
      mul_le_mul_of_nonneg_left hv hd]
  have hw {a : ℝ} (ha : f w*|a| ≤ (1+D)*V) : |a| ≤ (1+D)*C*V := by
    linarith only [mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_right h.val (abs_nonneg a)]
  exact ⟨hw h₁,hw h₂⟩
end Den

end CertReal

end
end Full77
