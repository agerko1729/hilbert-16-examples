import Quartic75.Late.LLPanelJ
import Quartic75.Late.LLArcBase

/-! # Errors of the weighted radicals on a level segment -/

namespace LateChord
open Quartic75 Set
open Dyadic.ChordForm (delta H₁ H₂)
open Cap75.Geom (prod plus minus sq divide)
noncomputable section
set_option autoImplicit false

variable {l s tol : ℝ}

/-- The residual controls the radical multiplied by its weight.
    In particular, this estimate never divides by the vanishing s². -/
private theorem weighted {t a b c f g x y : ℝ}
    (ht : 0 ≤ t) (ha : |a| ≤ 1) (hb : |b| ≤ 100)
    (hx : 0 ≤ x) (hx' : x ≤ 10) (hy : 1/10 ≤ y) (hg : |f-g| ≤ t)
    (hf : |f*(delta*a*x^2+b)+c| ≤ t) (he : g*(delta*a*y^2+b)+c = 0) :
    |f*a*x-g*a*y| ≤ 2100*t := by
  have hd : |delta| ≤ 12 := by
    rw [abs_of_pos Dyadic.ChordForm.delta_pos]; exact delta_bounds.2
  have hu : |x| ≤ 10 := by rw [abs_of_nonneg hx]; exact hx'
  have hk : |delta*a*x^2+b| ≤ 2000 :=
    (plus (prod (prod hd ha) (sq hu)) hb).trans (by norm_num)
  have hm : 1 ≤ delta*(x+y) := by
    have h := mul_le_mul delta_bounds.1 (show 1/10 ≤ x+y by linarith)
      (by norm_num) Dyadic.ChordForm.delta_pos.le
    linarith only [h]
  have hh : |g*a*(x-y)| ≤ t+t*2000 := by
    have hd' : g*a*(x-y)*(delta*(x+y)) =
        (f*(delta*a*x^2+b)+c) - (f-g)*(delta*a*x^2+b) := by
      linear_combination -he
    calc
      _ ≤ |g*a*(x-y)*(delta*(x+y))| := by
        rw [abs_mul (g*a*(x-y)),abs_of_nonneg (zero_le_one.trans hm)]
        exact le_mul_of_one_le_right (abs_nonneg _) hm
      _ ≤ _ := by rw [hd']; exact minus hf (prod hg hk)
  rw [show f*a*x-g*a*y = g*a*(x-y)+(f-g)*a*x by ring]
  exact (plus hh (prod (prod hg ha) hu)).trans (by linarith only [ht])

namespace Inside
variable (h : Inside l s)
include h

theorem v_identity :
    J s*(delta*s^2*(V l s)^2 - (Data.q:ℝ)*r l*s^2 + tau l) - tau l = 0 := by
  have h₁ := (eq_div_iff Dyadic.ChordForm.delta_pos.ne').mp h.V_sq
  have h₂ := sec_mul s
  have h₃ : 1/J s * J s = 1 := one_div_mul_cancel (J_pos _).ne'
  linear_combination J s*s^2*h₁ + J s*tau l*h₂ + tau l*h₃

theorem w_identity :
    J s*(delta*(D l s)^2 - 1 + (Data.p:ℝ) - (Data.p:ℝ)*z l s) + tau l = 0 := by
  have h₁ := (eq_div_iff Dyadic.ChordForm.delta_pos.ne').mp h.D_sq
  have h₂ : k l s * J s = tau l := div_mul_cancel₀ _ (J_pos _).ne'
  linear_combination J s*h₁ - h₂

theorem v_error {f x : ℝ} (ht : 0 ≤ tol) (hx : 0 ≤ x) (hx' : x ≤ 10)
    (hj : |f-J s| ≤ tol)
    (hv : |f*(delta*s^2*x^2 - (Data.q:ℝ)*r l*s^2 + tau l) - tau l| ≤ tol) :
    |f*s^2*x-J s*s^2*V l s| ≤ 2100*tol := by
  have hs : |s^2| ≤ 1 := (sq h.s_abs).trans (by norm_num)
  have hu : |tau l| ≤ 1 := by rw [abs_of_pos (tau_pos l)]; linarith only [h.scale]
  have hb : |tau l-(Data.q:ℝ)*r l*s^2| ≤ 100 :=
    (minus hu (prod (prod Cap75.Geom.qc h.r_abs) hs)).trans (by norm_num)
  refine weighted (c:= -tau l) ht hs hb hx hx' (le_trans (by norm_num) h.V_lower) hj ?_ ?_
  · convert hv using 1
    congr 1; ring
  · linear_combination h.v_identity

theorem w_error {f x : ℝ} (ht : 0 ≤ tol) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hj : |f-J s| ≤ tol)
    (hw : |f*(delta*x^2 - 1 + (Data.p:ℝ) - (Data.p:ℝ)*z l s) + tau l| ≤ tol) :
    |f*x-J s*D l s| ≤ 2100*tol := by
  have ho : |(1:ℝ)| ≤ 1 := by norm_num
  have hb : |(Data.p:ℝ)-1 - (Data.p:ℝ)*z l s| ≤ 100 :=
    (minus (minus Cap75.Geom.pc ho) (prod Cap75.Geom.pc h.z_abs)).trans (by norm_num)
  have hi : |f*1*x-J s*1*D l s| ≤ 2100*tol := by
    refine weighted (c:= tau l) ht ho hb hx (hx'.trans (by norm_num)) h.D_lower hj ?_ ?_
    · convert hw using 1
      congr 1; ring
    · linear_combination h.w_identity
  simpa only [mul_one] using hi
end Inside

theorem both_eq (l : ℝ) (sym : Bool) (s : ℝ) :
    both l sym s = 2*r l*J s*parts sym (z l s) s (V l s) (D l s) / (z l s)^2 := by
  have hj : J (-s) = J s := by simp only [J,neg_sq]
  have hz : z l (-s) = z l s := by simp only [z,neg_sq]
  have hv : V l (-s) = V l s := by simp only [V,sec,neg_eq_zero,neg_sq,hj]
  have hw : D l (-s) = D l s := by simp only [D,k,hj,hz]
  cases sym <;> simp only [both,parts,Bool.false_eq_true,if_false,if_true,F,U,W,hj,hz,hv,hw] <;> ring

theorem Inside.parts_error (h : Inside l s) {sym : Bool} {f x y : ℝ} (ht : 0 ≤ tol)
    (hv : |f*s^2*x-J s*s^2*V l s| ≤ 2100*tol)
    (hw : |f*y-J s*D l s| ≤ 2100*tol) :
    |f*parts sym (z l s) s x y - J s*parts sym (z l s) s (V l s) (D l s)| ≤ 5*10^8*tol := by
  have hv' := prod h.H2_bound hv
  have hw' := prod (prod h.H1_bound h.s_abs) hw
  cases sym
  · rw [show f*parts false (z l s) s x y - J s*parts false (z l s) s (V l s) (D l s) =
        H₂ (z l s)*(f*s^2*x-J s*s^2*V l s) + H₁ (z l s)*s*(f*y-J s*D l s) by
      simp only [parts,Bool.false_eq_true,if_false]; ring]
    exact (plus hv' hw').trans (by linarith only [ht])
  · rw [show f*parts true (z l s) s x y - J s*parts true (z l s) s (V l s) (D l s) =
        2*(H₂ (z l s)*(f*s^2*x-J s*s^2*V l s)) by
      simp only [parts,if_true]; ring]
    exact (prod (show |(2:ℝ)| ≤ 2 by norm_num) hv').trans (by linarith only [ht])

theorem ArcPanel.point_error {sym : Bool} {a b ji jf t : ℝ} {pj pv pw pr : ℝ → ℝ}
    (p : ArcPanel l tol sym a b ji jf pj pv pw pr) (ht : t ∈ Icc (-1:ℝ) 1)
    (h : Inside l (X a b t)) (hj : |pj t - J (X a b t)| ≤ tol) (hl : 0 ≤ tol) :
    |pr t - d a b*both l sym (X a b t)| ≤ 4*tol + d a b*(4*10^9*tol) := by
  let s := X a b t
  have hd : |d a b| ≤ d a b := (abs_of_nonneg (div_nonneg (sub_nonneg.mpr p.le) (by norm_num))).le
  have hv := h.v_error hl (p.v_pos _ ht) (p.v_bound _ ht) hj (p.v_res _ ht)
  have hw := h.w_error hl (p.w_pos _ ht) (p.w_bound _ ht) hj (p.w_res _ ht)
  have hp := prod (prod (prod hd (show |(2:ℝ)| ≤ 2 by norm_num)) h.r_abs)
    (h.parts_error (sym:=sym) hl hv hw)
  have he : (z l s)^2 * both l sym s =
      2*r l*J s*parts sym (z l s) s (V l s) (D l s) := by
    rw [both_eq,mul_div_cancel₀ _ (pow_ne_zero _ h.z_pos.ne')]
  have hf : |(z l s)^2*(pr t-d a b*both l sym s)| ≤ tol + d a b*2*1*(5*10^8*tol) := by
    rw [show (z l s)^2*(pr t-d a b*both l sym s) =
      ((z l s)^2*pr t - d a b*2*r l*pj t*parts sym (z l s) s (pv t) (pw t)) +
      d a b*2*r l*(pj t*parts sym (z l s) s (pv t) (pw t) -
        J s*parts sym (z l s) s (V l s) (D l s)) by linear_combination -d a b*he]
    exact plus (p.r_res t ht) hp
  have h₁ : 1/4 ≤ (z l s)^2 := by nlinarith only [h.z_lower]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hf
  change |pr t - d a b*both l sym s| ≤ _
  linarith only [hf,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (pr t-d a b*both l sym s))]

#print axioms ArcPanel.point_error
end
end LateChord
