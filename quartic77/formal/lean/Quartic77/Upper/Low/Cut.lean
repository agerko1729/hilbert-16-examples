import Quartic77.Upper.Low.Reference

/-! # Elimination of the paired log singularities -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (epX)
open Low77.Fractions (alpha sl sr root root_dist root_sq Qpoly l0 l1 l2 l3 y4)
open Low77.Fractions.Bound
open Ring77 (cut)
open Ring77.OuterEnd (rest)
open Quartic77.Fixed.Dyadic.Contact (a_pos)
noncomputable section
set_option autoImplicit false
variable {F x y i o l m : ℝ} {j : Bool}

theorem Hit.gaps (h : Hit F x) : x-epX false ≠ 0 ∧ epX true-x ≠ 0 := by
  have hh := h.neg.ne
  rw [Low77.K_split] at hh
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩

theorem Hit.logs (h : Hit F x) :
    Chart.m*(F-Real.log (Q x)) = Real.log Quartic77.Fixed.Dyadic.Contact.a +
      Real.log (x-epX false)+Real.log (epX true-x) := by
  obtain ⟨hl,hr⟩ := h.gaps
  have he : Real.log (Q x)+Real.log (K x)/Chart.m = F := h.level
  rw [Low77.K_split,Real.log_mul (mul_ne_zero a_pos.ne' hl) hr,Real.log_mul a_pos.ne' hl] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

theorem cut_inner (h : Site false F i l) (g : Site true F m o) :
    |cut m - cut i - (-534122-185764*F)| ≤ 20 := by
  let f (j : Bool) := if j then m else i
  have he : cut m-cut i=alpha*F+intercept f := by
    unfold intercept crossing
    simp only [f,if_true,Bool.false_eq_true,if_false]
    unfold alpha cut Low77.Fractions.primitive
    rw [Real.log_mul (mul_ne_zero a_pos.ne' g.inn.gaps.1) h.inn.gaps.2,
      Real.log_mul a_pos.ne' g.inn.gaps.1]
    linear_combination sl*h.inn.logs-sr*g.inn.logs
  rw [he]
  apply affine_error (by linarith only [h.band.lo]) (by linarith only [h.band.upper])
  intro j
  cases j
  · exact h.near.trans (by norm_num)
  · exact g.near.trans (by norm_num)

theorem inner_bound (h : Site false F i l) (g : Site true F m o) :
    -600000 ≤ cut m-cut i ∧ cut m-cut i ≤ if Real.exp F ≤ 9/1000 then 495300 else 350000 := by
  have hh := abs_le.mp (cut_inner h g)
  refine ⟨by linarith only [hh.1,h.band.upper],?_⟩
  split
  · linarith only [hh.2,h.band.lo]
  · rename_i hn
    have hb := Low77.Turn.LogOK.bounds (l:=9) (r:=9) (n:=1000)
      (u:= -475) (v:= -465) (m:=100) (by decide +kernel) (x:=9/1000) (by norm_num)
    push_cast at hb
    linarith only [hh.2,hb.1,(Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<9/1000)).mpr (le_of_not_ge hn)]

theorem Hit.width (h : Hit F x) : |x| ≤ 1 := by
  have he := h.pos
  rw [Low77.Q_eq] at he
  rw [abs_le]
  constructor <;> nlinarith only [he,sq_nonneg Peak77.d]

theorem logq (hx : 389/100000 ≤ Q x) : |Real.log (Q x)| ≤ 6 := by
  have he : Q x ≤ 1 := by rw [Low77.Q_eq];nlinarith only [sq_nonneg x,sq_nonneg Peak77.d]
  have hh := Low77.Turn.LogOK.bounds (l:=389) (r:=100000) (n:=100000) (u:= -6) (v:=1) (m:=1)
    (by decide +kernel) (x:=Q x) (by push_cast;constructor <;>linarith only [he,hx])
  push_cast at hh
  rw [abs_le];constructor <;>linarith only [hh.1,hh.2]

theorem logroot (h : Hit F x) (hx : 389/100000 ≤ Q x) :
    |Real.log (Low77.Fractions.root+x)-Real.log (Low77.Fractions.root-x)| ≤ 8 := by
  obtain ⟨ha,hb⟩ := root_dist h.pos
  have he : Real.log (Low77.Fractions.root+x)+Real.log (Low77.Fractions.root-x) = Real.log (Q x) := by
    rw [←Real.log_mul ha.ne' hb.ne',Qpoly,←root_sq]
    congr 1
    ring
  have hr := rootF.range 0 1 1 (by decide +kernel)
  push_cast at hr
  have ⟨hl,hu⟩ := abs_le.mp h.width
  rw [abs_le]
  constructor <;> linarith only [he,hr.2,hl,hu,(abs_le.mp (logq hx)).1,
    Real.log_le_sub_one_of_pos ha,Real.log_le_sub_one_of_pos hb]

theorem logwide (h : 1/20000 ≤ |x|) (k : |x| ≤ 3) : |Real.log x| ≤ 12 := by
  have hh := Low77.Turn.LogOK.bounds (l:=1) (r:=60000) (n:=20000) (u:= -12) (v:=2) (m:=1)
    (by decide +kernel) (x:=|x|) (by push_cast;constructor <;>linarith only [h,k])
  push_cast at hh
  rw [Real.log_abs] at hh
  rw [abs_le];constructor <;>linarith only [hh.1,hh.2]

theorem remote.logs (h : remote j x) :
    |Real.log (x-epX false)| ≤ 12 ∧ |Real.log (epX true-x)| ≤ 12 := by
  have hu := Low77.ep_left
  have hv := Low77.ep_right
  cases j <;> simp only [remote,Bool.false_eq_true,if_true,if_false] at h <;>
    constructor <;> apply logwide <;>
    first | rw [abs_of_pos (by linarith only [hu.1,hu.2,hv.1,hv.2,h.1,h.2])]
          | rw [abs_of_neg (by linarith only [hu.1,hu.2,hv.1,hv.2,h.1,h.2])]
  all_goals linarith only [hu.1,hu.2,hv.1,hv.2,h.1,h.2]

theorem Site.plus_logs (h : Site true F i o) :
    |Real.log (i-epX false)| ≤ 34000 ∧ |Real.log (epX true-i)| ≤ 34000 := by
  have hq := abs_le.mp (logq (x:=i) (by linarith only [h.high]))
  have ha : |Real.log Quartic77.Fixed.Dyadic.Contact.a| ≤ 12 := by
    apply logwide <;> rw [abs_of_pos a_pos] <;> linarith only [Low77.a_range.1,Low77.a_range.2]
  have hl : |Real.log (i-epX false)| ≤ 12 := by
    have hh := abs_le.mp h.near
    have hin : 0 < i-epX false := by linarith only [hh.1,Low77.ep_right.1,Low77.ep_left.2]
    apply logwide <;> rw [abs_of_pos hin] <;>
      linarith only [hh.1,hh.2,Low77.ep_right.1,Low77.ep_right.2,Low77.ep_left.1,Low77.ep_left.2]
  have hf := h.inn.logs
  rw [Chart.m_eq] at hf
  refine ⟨hl.trans (by norm_num),abs_le.mpr ?_⟩
  constructor <;> linarith only [hf,h.band.lo,h.band.upper,hq.1,hq.2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

private theorem bound {v : _root_.Dyadic.Box} {t : ℝ} (h : Low77.Bounds.Fit v t) (p : ℤ)
    (hk : 0 < (1:ℤ) ∧ -p*_root_.Dyadic.S ≤ v.lo*1 ∧ v.hi*1 ≤ p*_root_.Dyadic.S) : |t| ≤ p := by
  simpa only [Int.cast_neg,Int.cast_one,div_one,abs_le] using h.range (-p) p 1 hk

theorem product {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) : |a*b| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

theorem rest_bound (h : Hit F x) (hx : 389/100000 ≤ Q x)
    (hl : |Real.log (x-epX false)| ≤ y) (hr : |Real.log (epX true-x)| ≤ y) :
    |rest x| ≤ 480+68*y := by
  have h₁ := abs_le.mp (product (bound y4F 2 (by decide +kernel)) h.width)
  have h₂ := abs_le.mp (product (bound l2F 34 (by decide +kernel)) (logq hx))
  have h₃ := abs_le.mp (product (bound l3F 34 (by decide +kernel)) (logroot h hx))
  have h₄ := abs_le.mp (product (bound slF 1 (by decide +kernel)) hl)
  have h₅ := abs_le.mp (product (bound srF 67 (by decide +kernel)) hr)
  push_cast at h₁ h₂ h₃ h₄ h₅
  rw [rest,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

theorem l_bounds : |l0| ≤ 1 ∧ |l1| ≤ 1100 :=
  ⟨by simpa only [Int.cast_one] using bound l0F 1 (by decide +kernel),
   by simpa only [Int.cast_ofNat] using bound l1F 1100 (by decide +kernel)⟩

end
end Lower77.Low
