import Quartic75.Exterior.AROuterEnd

/-! # Bounds on the logarithms in the outer cut -/
namespace RingChord.OuterEnd
open Quartic75 LowChord.Bounds LowChord.Fractions.Bound
open LowChord (epX)
open LowChord.Fractions (root root_sq root_dist Qpoly y4 l0 l1 l2 l3 sl sr)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F s : ℝ} {j : Bool}

def rest (s : ℝ) := y4*s + l2*Real.log (Q s) + l3*(Real.log (root+s)-Real.log (root-s)) +
  sl*Real.log (s-epX false) + sr*Real.log (epX true-s)

theorem cut_eq (s : ℝ) : cut s = (l0*s+l1)/Q s + rest s := by
  unfold cut LowChord.Fractions.primitive LowChord.Fractions.regular rest
  ring

private theorem logq (h : Hit false j F s) : |Real.log (Q s)| ≤ 1-F := by
  have he : Real.log (Q s)+Real.log (K s)/Chart.m = F := h.level
  have hl := ((logF (narrow := false) (j := j) h.outerFit).div mF (by decide +kernel)).range
    (-1) 1 1 (by cases j <;> decide +kernel)
  rw [Real.log_neg_eq_log] at hl
  push_cast at hl
  have hp : Q s < 6/1000 := h.edge.1
  rw [abs_of_nonpos (Real.log_nonpos h.pos.le (by linarith only [hp]))]
  linarith only [hl.2,he]

/-- The sum of the two logarithms is log Q. Each summand is bounded above. -/
private theorem logroot (h : Hit false j F s) : |Real.log (root+s)-Real.log (root-s)| ≤ 3-F := by
  obtain ⟨ha,hb⟩ := root_dist h.pos
  have he : Real.log (root+s)+Real.log (root-s) = Real.log (Q s) := by
    rw [← Real.log_mul ha.ne' hb.ne',Qpoly,← root_sq]
    congr 1
    ring
  have hr := rootF.range 0 1 1 (by decide +kernel)
  push_cast at hr
  have ⟨hx,hy⟩ := abs_lt.mp h.size
  have hl := (abs_le.mp (logq h)).1
  rw [abs_le]
  constructor <;> linarith only [he,hr.2,hx,hy,hl,Real.log_le_sub_one_of_pos ha,Real.log_le_sub_one_of_pos hb]

private theorem loggap (h : Hit false j F s) (i : Bool) : |Real.log (s-epX i)| ≤ 3 := by
  have he := (EF i).range (-91) 91 100 (by cases i <;> decide +kernel)
  push_cast at he
  have hp : |epX i| ≤ 91/100 := by rw [abs_le]; constructor <;> linarith only [he.1,he.2]
  have ha : 5/100 ≤ |s-epX i| := by
    linarith only [abs_sub_abs_le_abs_sub s (epX i),h.outer_size,hp]
  have hb : |s-epX i| ≤ 200/100 := by
    linarith only [abs_sub s (epX i),h.size,hp]
  have hd : LowChord.LogOK 5 200 100 (-3) 1 1 := by decide +kernel
  have hr := hd.bounds (x := |s-epX i|) (by push_cast; exact ⟨ha,hb⟩)
  push_cast at hr
  rw [Real.log_abs] at hr
  rw [abs_le]
  constructor <;> linarith only [hr.1,hr.2]

private theorem product {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    -(u*v) ≤ a*b ∧ a*b ≤ u*v := by
  rw [← abs_le,abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem bound {v : Dyadic.Box} {t : ℝ} (h : Fit v t) (p : ℤ)
    (hk : 0 < (1:ℤ) ∧ -p*Dyadic.S ≤ v.lo*1 ∧ v.hi*1 ≤ p*Dyadic.S) : |t| ≤ p := by
  simpa only [Int.cast_neg,Int.cast_one,div_one,abs_le] using h.range (-p) p 1 hk

theorem rest_bound (h : Hit false j F s) : |rest s| ≤ 110-20*F := by
  have h₁ := product (bound y4F 2 (by decide +kernel)) h.size.le
  have h₂ := product (bound l2F 10 (by decide +kernel)) (logq h)
  have h₃ := product (bound l3F 10 (by decide +kernel)) (logroot h)
  have h₄ := product (bound slF 1 (by decide +kernel)) (loggap h false)
  have h₅ := product (bound srF 19 (by decide +kernel)) (loggap h true)
  push_cast at h₁ h₂ h₃ h₄ h₅
  rw [rest,show epX true-s = -(s-epX true) by ring,Real.log_neg_eq_log,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

theorem rest_diff (hf : F ∈ band) : |diff false rest F| ≤ 220-40*F := by
  have ⟨ha,hb⟩ := abs_le.mp (rest_bound (hit false true hf))
  have ⟨hc,hd⟩ := abs_le.mp (rest_bound (hit false false hf))
  rw [diff,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]

#print axioms rest_diff
end
end RingChord.OuterEnd
