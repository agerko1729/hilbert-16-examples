import Quartic77.Full.FOData

/-! # Weighted coefficient majorants in the level coordinate

A witness is a finite Horner expansion. Its bound dominates the
sum of absolute coefficients weighted by successive powers of 10^28.
-/
namespace Full77.Level
open Set
noncomputable section
set_option autoImplicit false

def R : ℝ := 10^28
theorem R_pos : 0 < R := by unfold R; positivity

inductive Major : (ℝ → ℝ) → ℝ → Prop where
  | const {c M : ℝ} (h : |c| ≤ M) : Major (fun _ => c) M
  | horner {f : ℝ → ℝ} {c M N : ℝ}
      (hf : Major f M) (hc : |c|+R*M ≤ N) : Major (fun w => c+w*f w) N

namespace Major
variable {f g : ℝ → ℝ} {M N c x : ℝ}

theorem nn (h : Major f M) : 0 ≤ M := by
  induction h with
  | const h => exact (abs_nonneg _).trans h
  | horner _ h ih => exact (add_nonneg (abs_nonneg _) (mul_nonneg R_pos.le ih)).trans h

theorem mono (h : Major f M) (he : M ≤ N) : Major f N := by
  cases h with
  | const h => exact const (h.trans he)
  | horner hf h => exact horner hf (h.trans he)

theorem size (h : Major f M) (hx : |x| ≤ R) : |f x| ≤ M := by
  induction h with
  | const h => exact h
  | horner _ hc ih =>
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans hc)
    rw [abs_mul]
    exact mul_le_mul hx ih (abs_nonneg _) R_pos.le

theorem has (h : Major f M) (hx : |x| ≤ 1) :
    ∃ y, HasDerivAt f y x ∧ |f x|+|y| ≤ M := by
  induction h with
  | const h => exact ⟨0,hasDerivAt_const _ _,by simpa only [abs_zero,add_zero] using h⟩
  | @horner g c N M hg hc ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨_,((hasDerivAt_id' x).mul hy).const_add c,?_⟩
    have hl (v : ℝ) : |x*v| ≤ |v| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hx
    change |c+x*g x| + |1*g x+x*y| ≤ M
    rw [one_mul]
    have ht := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ R by norm_num [R]) hg.nn
    linarith only [hc,he,hl (g x),hl y,abs_add_le c (x*g x),abs_add_le (g x) (x*y),
      abs_nonneg y,ht]

theorem scale (h : Major f M) (hc : |c| ≤ N) : Major (fun x => c*f x) (N*M) := by
  have hn := (abs_nonneg _).trans hc
  induction h with
  | const h => exact const (by rw [abs_mul]; exact mul_le_mul hc h (abs_nonneg _) hn)
  | @horner g a U T h hg ih =>
    rw [show (fun x => c*(a+x*g x)) = (fun x => c*a+x*(c*g x)) by funext x; ring]
    apply horner ih
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hg hn,mul_le_mul_of_nonneg_right hc (abs_nonneg a)]

theorem neg (h : Major f M) : Major (fun x => -f x) M := by
  simpa only [neg_one_mul,one_mul] using h.scale (show |(-1:ℝ)| ≤ 1 by norm_num)

theorem const_add (h : Major f M) (hc : |c| ≤ N) : Major (fun x => c+f x) (N+M) := by
  cases h with
  | const h => exact const ((abs_add_le _ _).trans (add_le_add hc h))
  | @horner g a U T h hg =>
    simp only [←add_assoc]
    exact horner h (by linarith only [hg,abs_add_le c a,hc])

theorem add (h : Major f M) (k : Major g N) : Major (fun x => f x+g x) (M+N) := by
  induction h generalizing g N with
  | const h => exact k.const_add h
  | @horner f a U T h hf ih =>
    cases k with
    | const k => simpa only [add_comm] using (horner h hf).const_add k
    | @horner g b V S k hg =>
      rw [show (fun x => a+x*f x+(b+x*g x)) = (fun x => a+b+x*(f x+g x)) by funext x; ring]
      exact horner (ih k) (by linarith only [abs_add_le a b,hf,hg])

theorem sub (h : Major f M) (k : Major g N) : Major (fun x => f x-g x) (M+N) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem shift (h : Major f M) : Major (fun x => x*f x) (R*M) := by
  simpa only [zero_add] using horner h (show |(0:ℝ)|+R*M ≤ R*M by simp)

theorem var : Major (fun x => x) R := by
  simpa only [mul_one] using (const (show |(1:ℝ)| ≤ 1 by norm_num)).shift

theorem mul (h : Major f M) (k : Major g N) : Major (fun x => f x*g x) (M*N) := by
  induction h with
  | const h => exact k.scale h
  | @horner f a U T h hf ih =>
    rw [show (fun x => (a+x*f x)*g x) = (fun x => a*g x+x*(f x*g x)) by funext x; ring]
    exact ((k.scale (c:=a) le_rfl).add ih.shift).mono
      (by linarith only [mul_le_mul_of_nonneg_right hf k.nn])

/-- Synthetic division loses at least the weight of one coefficient,
up to a factor of two. -/
theorem diff (h : Major f M) (hx : |x| ≤ 26) :
    ∃ g, Major g ((2/R)*M) ∧ ∀ y, f y = f x+(y-x)*g y := by
  induction h with
  | @const c M hc =>
    have hm := mul_nonneg (show (0:ℝ) ≤ 2/R from div_nonneg (by norm_num) R_pos.le)
      ((abs_nonneg _).trans hc)
    exact ⟨_,const (c:=0) (by simpa only [abs_zero] using hm),by intro; ring⟩
  | @horner f a U T h hf ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,(h.add (hg.scale hx)).mono ?_,?_⟩
    · unfold R at *
      linarith only [hf,h.nn,abs_nonneg a]
    · intro y
      linear_combination x * he y

end Major
end
end Full77.Level
