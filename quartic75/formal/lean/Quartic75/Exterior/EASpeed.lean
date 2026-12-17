import Quartic75.Exterior.EACoordsRoot

/-! # Size of the variation of the fan direction -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

def Speed (f : ℝ → ℝ) (x C : ℝ) := ∃ v, HasDerivAt f v x ∧ |v| ≤ C
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}

variable {C E P Q : ℝ}

lemma hd (hf : Speed f x C) : HasDerivAt f (deriv f x) x :=
  hf.choose_spec.1.differentiableAt.hasDerivAt
lemma bound (hf : Speed f x C) : |deriv f x| ≤ C := by rw [hf.choose_spec.1.deriv]; exact hf.choose_spec.2
lemma nn (hf : Speed f x C) : 0 ≤ C := (abs_nonneg _).trans hf.bound
lemma le (hf : Speed f x C) (h : C ≤ E) : Speed f x E := ⟨_,hf.hd,hf.bound.trans h⟩

lemma small {x y z : ℝ} (hy : 0 ≤ y) (h : y ≤ x ∧ x ≤ z) : |x| ≤ z := by
  rw [abs_of_nonneg (hy.trans h.1)]; exact h.2
lemma prod {x y : ℝ} (hx : |x| ≤ P) (hy : |y| ≤ Q) : |x*y| ≤ P*Q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma mul (hf : Speed f x C) (hg : Speed g x E) (h₁ : |f x| ≤ P) (h₂ : |g x| ≤ Q) :
    Speed (fun y => f y*g y) x (C*Q+P*E) :=
  ⟨_,hf.hd.mul hg.hd,(abs_add_le _ _).trans (add_le_add (prod hf.bound h₂) (prod h₁ hg.bound))⟩

lemma add (hf : Speed f x C) (hg : Speed g x E) : Speed (fun y => f y+g y) x (C+E) :=
  ⟨_,hf.hd.add hg.hd,(abs_add_le _ _).trans (add_le_add hf.bound hg.bound)⟩

lemma sub (hf : Speed f x C) (hg : Speed g x E) : Speed (fun y => f y-g y) x (C+E) :=
  ⟨_,hf.hd.sub hg.hd,(abs_sub _ _).trans (add_le_add hf.bound hg.bound)⟩

lemma cmul {a : ℝ} (hf : Speed f x C) (ha : |a| ≤ P) : Speed (fun y => a*f y) x (P*C) :=
  ⟨_,hf.hd.const_mul a,prod ha hf.bound⟩
lemma mulc {a : ℝ} (hf : Speed f x C) (ha : |a| ≤ P) : Speed (fun y => f y*a) x (C*P) :=
  ⟨_,hf.hd.mul_const a,prod hf.bound ha⟩
lemma cadd (hf : Speed f x C) (a : ℝ) : Speed (fun y => a+f y) x C := ⟨_,hf.hd.const_add a,hf.bound⟩
lemma subc (hf : Speed f x C) (a : ℝ) : Speed (fun y => f y-a) x C := ⟨_,hf.hd.sub_const a,hf.bound⟩
lemma sq (hf : Speed f x C) (ha : |f x| ≤ P) : Speed (fun y => f y^2) x (C*P+P*C) := by
  simp only [pow_two]; exact hf.mul hf ha ha
lemma divc {a : ℝ} (hf : Speed f x C) (ha : 0 < a) : Speed (fun y => f y/a) x (C/a) := by
  refine ⟨_,hf.hd.div_const a,?_⟩
  rw [abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right hf.bound ha.le

lemma div (hf : Speed f x C) (hg : Speed g x E) (h : 0 < Q) (hl : Q ≤ g x) (hu : |f x/g x| ≤ P) :
    Speed (fun y => f y/g y) x ((C+P*E)/Q) := by
  have he := h.trans_le hl
  have ht := hf.hd.div hg.hd he.ne'
  refine ⟨(deriv f x - (f x/g x)*deriv g x)/g x,ht.congr_deriv (by field_simp),?_⟩
  rw [abs_div,abs_of_pos he]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h hl).trans
    (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hf.bound (prod hu hg.bound))) h.le)

lemma sqrt (hf : Speed f x C) (h : 0 < Q) (hl : Q ≤ Real.sqrt (f x)) :
    Speed (fun y => Real.sqrt (f y)) x (C/(2*Q)) := by
  have he := h.trans_le hl
  refine ⟨_,hf.hd.sqrt (Real.sqrt_pos.mp he).ne',?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (f x))]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0<2*Q) (by linarith only [hl])).trans
    (div_le_div_of_nonneg_right hf.bound (by positivity))

lemma ax (j : Bool) (hf : Speed f x C) : Speed (fun y => nx j (f y)) x (2*C) := by
  have hp : 0 < 1+(f x)^2 := by positivity
  have hi := hf.hd
  have hx := ((hi.const_mul (-2)).const_mul (sgn j)).div ((hi.pow 2).const_add 1) hp.ne'
  refine ⟨(-2*ny j (f x))*deriv f x/(1+(f x)^2),hx.congr_deriv ?_,?_⟩
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,ny]
    field_simp; ring
  rw [abs_div,abs_of_pos hp]
  apply le_trans (div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg (f x)]))
  apply prod _ hf.bound
  rw [abs_mul,abs_neg,abs_two]
  linarith only [ny_bound j (f x)]

lemma ay (j : Bool) (hf : Speed f x C) : Speed (fun y => ny j (f y)) x (2*C) := by
  have hp : 0 < 1+(f x)^2 := by positivity
  have hi := hf.hd
  have hx := (((hi.pow 2).const_sub 1).const_mul (sgn j)).div ((hi.pow 2).const_add 1) hp.ne'
  refine ⟨(2*nx j (f x))*deriv f x/(1+(f x)^2),hx.congr_deriv ?_,?_⟩
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,nx]
    field_simp; ring
  rw [abs_div,abs_of_pos hp]
  apply le_trans (div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg (f x)]))
  apply prod _ hf.bound
  rw [abs_mul,abs_two]
  linarith only [nx_bound j (f x)]

lemma cb : |c| ≤ 1 := abs_le.mpr ⟨by linarith only [c_bounds.1],by linarith only [c_bounds.2]⟩
lemma eb : |e| ≤ 1 := abs_le.mpr ⟨by linarith only [e_bounds.1],by linarith only [e_bounds.2]⟩
lemma db : |d| ≤ 26/100 := abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩
lemma pb : |p| ≤ 2 := abs_le.mpr ⟨by linarith only [p_bounds.1],by linarith only [p_bounds.2]⟩
lemma qb : |q| ≤ 13 := abs_le.mpr ⟨by linarith only [q_bounds.1],by linarith only [q_bounds.2]⟩

lemma au (j : Bool) (hf : Speed f x C) : Speed (fun y => nu j (f y)) x (4*C) :=
  (((ax j hf).cmul cb).sub ((ay j hf).cmul eb)).le (by linarith)
lemma aw (j : Bool) (hf : Speed f x C) : Speed (fun y => nw j (f y)) x (4*C) :=
  (((ax j hf).cmul eb).add ((ay j hf).cmul cb)).le (by linarith)

end Speed

end
end Annular75
