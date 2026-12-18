import Quartic77.Upper.Exterior.SlopeRise

/-!
# Exclusion on a monotone stretch and the short reversal after it

Only the order and margins of a tested bracket are used. Its
orientation follows from monotonicity of the weighted period.
-/
namespace Lower77.Rise
open Quartic77.Fixed
open Peak77 (WindowData)
open Set Box.Gate
noncomputable section
set_option autoImplicit false
variable {n : ℕ} {F : ℝ} {i : Bool}
local notation "m" => Chart.m
local notation "I" => Peak77.Scalar.strip false

def low (W : WindowData false n) (j : Fin n) := Peak77.F0-W.hi j
def high (W : WindowData false n) (j : Fin n) := Peak77.F0-W.lo j

variable (W : WindowData false n) (j : Fin n)

theorem low_h : h (low W j)=W.hi j := sub_sub_cancel _ _
theorem high_h : h (high W j)=W.lo j := sub_sub_cancel _ _
theorem order : low W j ≤ high W j := sub_le_sub_left (W.windows j).2.1.le _
theorem low_in : h (low W j) ∈ I := by
  rw [low_h]; exact Peak77.Scalar.launch_subset (W.launch ⟨(W.windows j).2.1.le,le_rfl⟩)
theorem high_in : h (high W j) ∈ I := by
  rw [high_h]; exact Peak77.Scalar.launch_subset (W.launch ⟨le_rfl,(W.windows j).2.1.le⟩)

private theorem opposite (i : Bool) :
    (signal i (low W j)< -dev ∧ dev<signal i (high W j)) ∨
    (signal i (high W j)< -dev ∧ dev<signal i (low W j)) := by
  have hl := W.left j
  have hr := W.right j
  have hz := W.abs_sign j
  have he : W.sign j = 1 ∨ W.sign j = -1 := by
    rcases le_total 0 (W.sign j) with h|h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hz)
    · rw [abs_of_nonpos h] at hz; exact Or.inr (by linarith only [hz])
  unfold signal orient test
  rw [low_h,high_h]
  change W.sign j *_ < -dev at hl
  change dev < W.sign j *_ at hr
  rcases he with he|he <;> rw [he] at hl hr <;> cases i <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;>
    first | exact Or.inl ⟨by linarith only [hr],by linarith only [hl]⟩
          | exact Or.inr ⟨by linarith only [hl],by linarith only [hr]⟩

private theorem margin (hd : ∀ t ∈ Icc (low W j) (high W j), dev ≤ slope i t) :
    val i dev (low W j) < 0 ∧ 0 < val i (-dev) (high W j) := by
  rcases opposite W j i with h|h
  · exact ⟨mul_neg_of_pos_of_neg (E_pos _) (by linarith only [h.1]),
      mul_pos (E_pos _) (by linarith only [h.2])⟩
  have hm := increasing (low_in W j) (high_in W j) (order W j) hd (show -dev ≤ 0 by linarith only [dev_pos])
  have hl : 0 < val i 0 (low W j) := mul_pos (E_pos _) (by linarith only [h.2,dev_pos])
  have hr : val i 0 (high W j) < 0 := mul_neg_of_pos_of_neg (E_pos _) (by linarith only [h.1,dev_pos])
  exact ((hl.trans_le hm).not_gt hr).elim

structure Run (W : WindowData false n) (j : Fin n) (i : Bool) (p a b c d k : ℝ) : Prop where
  left : p ≤ low W j
  right : high W j ≤ a
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  close : m*(d-a) ≤ 1
  long : 6*(d-c) ≤ b-a
  margin : dev ≤ k
  normal : ∀ t ∈ Icc p c, h t ∈ I → dev ≤ slope i t
  strong : ∀ t ∈ Icc a b, h t ∈ I → 2*k ≤ slope i t
  reverse : ∀ t ∈ Icc c d, h t ∈ I → -k ≤ slope i t

variable {W j} {p a b c d k : ℝ}

theorem Run.window (r : Run W j i p a b c d k) (hf : h F ∈ I)
    (he : |test F| ≤ dev) (hm : F ∈ Icc p d) : h F ∈ Icc (W.lo j) (W.hi j) := by
  have ho := order W j
  have hl := low_in W j
  have hh := high_in W j
  have hac := r.ab.trans r.bc
  have hhc := r.right.trans hac
  have hph := r.left.trans ho
  obtain ⟨h₁,h₂⟩ := Rise.margin W j (fun t ht =>
    r.normal t ⟨r.left.trans ht.1,ht.2.trans hhc⟩ (within hl hh ht))
  have hxy : low W j ≤ F := by
    by_contra! hu
    have hx := increasing hf hl hu.le (fun t ht =>
      r.normal t ⟨hm.1.trans ht.1,ht.2.trans (ho.trans hhc)⟩ (within hf hl ht))
      (show -dev ≤ dev by linarith only [dev_pos])
    exact (distant_neg (hx.trans_lt h₁)).not_ge he
  have hyx : F ≤ high W j := by
    by_contra! hv
    have hp {x : ℝ} (hx : high W j ≤ x) (hxc : x ≤ c) (hxf : x ≤ F) : 0 < val i (-dev) x := by
      have ht := within hh hf ⟨hx,hxf⟩
      exact h₂.trans_le (increasing hh ht hx (fun t hz =>
        r.normal t ⟨hph.trans hz.1,hz.2.trans hxc⟩ (within hh ht hz)) le_rfl)
    rcases le_total F c with hu|hu
    · exact (distant_pos (hp hv.le hu le_rfl)).not_ge he
    have ha := within hh hf ⟨r.right,hac.trans hu⟩
    have hd := reversal ha hf r.ab r.bc hu hm.2 r.close r.long r.margin
      (fun t ht => r.strong t ht (within ha hf ⟨ht.1,ht.2.trans (r.bc.trans hu)⟩))
      (fun t ht => r.normal t ⟨hph.trans (r.right.trans (r.ab.trans ht.1)),ht.2⟩
        (within ha hf ⟨r.ab.trans ht.1,ht.2.trans hu⟩))
      (fun t ht => r.reverse t ⟨ht.1,ht.2.trans hm.2⟩ (within ha hf ⟨hac.trans ht.1,ht.2⟩))
      (hp r.right hac (hac.trans hu))
    exact hd.not_ge he
  exact ⟨(high_h W j).symm.trans_le (sub_le_sub_left hyx _),
    (sub_le_sub_left hxy _).trans_eq (low_h W j)⟩

end
end Lower77.Rise
