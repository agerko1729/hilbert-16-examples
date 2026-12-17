import Quartic75.Exterior.EALines
import Quartic75.Exterior.EAFan

/-! # Comparing the angular coordinate and the wall derivative along rays -/
namespace Annular75.Fan
noncomputable section
open Real
set_option autoImplicit false
variable {δ u x y : ℝ}

theorem ep_pair : PairBound tiny 1 (ep true) (ep false) := by
  have h : eps ≤ tiny := eps_small.le.trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num)) (by decide : 1 ≤ 10))
  simp only [ep,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,by norm_num,?_⟩
  · rw [abs_of_pos eps_pos]
    linarith only [h,tiny_small]
  · simpa only [sub_zero,abs_of_pos eps_pos,one_mul] using h

structure Parts (δ u x y : ℝ) : Prop where
  err : tiny ≤ δ
  v : Twin δ (10^2) (fun _ r => r*u) x y
  p : Twin δ (10^4) (fun b r => plus b (r*u)) x y
  n : Twin δ (10^4) (fun b r => minus b (r*u)) x y
  py : Twin δ (10^4) (fun b r => plusY b (r*u)) x y
  ny : Twin δ (10^4) (fun b r => minusY b (r*u)) x y

theorem parts (hu : |u| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ δ) (he : tiny ≤ δ) : Parts δ u x y := by
  have hn : |-u| ≤ 1 := by rwa [abs_neg]
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  refine ⟨he,?_,stretch_twin hu h1 hx hy hxy he,?_,stretchD_twin hu h1 hx hy hxy he,?_⟩
  · simpa only [zero_add] using coord_twin (v:=0) hu (by norm_num) hx hy hxy
  · simpa only [minus,sub_eq_add_neg,mul_neg] using stretch_twin hn h1 hx hy hxy he
  · simpa only [minusY,sub_eq_add_neg,mul_neg] using (stretchD_twin hn h1 hx hy hxy he).neg

namespace Parts
variable (t : Parts δ u x y)
include t
theorem nonneg : 0 ≤ δ := tiny_pos.le.trans t.err

private theorem recip : Twin δ (10^16) (fun b r => (plus b (r*u)+minus b (r*u))⁻¹) x y := by
  have h := t.p.add t.n
  have hx := sum_lower true (x*u)
  have hy := sum_lower false (y*u)
  have hi := h.val.inv t.nonneg (k:=2) (by norm_num) hx hy
  have dx := h.left.hasDerivAt.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hx))
  have dy := h.right.hasDerivAt.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hy))
  apply Cap75.Twin.of_der dx dy (hi.mono t.nonneg (by norm_num))
  simpa only [div_eq_mul_inv,← inv_pow,pow_two,mul_inv_rev] using
    (h.der.neg.mul (hi.mul hi)).mono t.nonneg (D:=10^16) (by norm_num)

theorem coord : Twin δ (10^45) (fun b r => fan b (r*u)) x y := by
  simp only [fan,div_eq_mul_inv]
  exact ((t.p.sub t.n).mul t.recip t.nonneg).mono t.nonneg (by norm_num)

theorem slope : Twin δ (10^45) (fun b r => fanY b (r*u)) x y := by
  simp only [fanY,div_eq_mul_inv,pow_two,mul_inv_rev]
  have h2 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(2:ℝ)| ≤ 2)
  have h := (t.py.mul t.n t.nonneg).sub (t.p.mul t.ny t.nonneg)
  exact ((h2.mul h t.nonneg).mul (t.recip.mul t.recip t.nonneg) t.nonneg).mono t.nonneg (by norm_num)

theorem wall : Twin δ (10^45) (fun b r => depthY b (r*u)) x y := by
  simp only [depthY,div_eq_mul_inv]
  have h2 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(2:ℝ)| ≤ 2)
  have h12 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(12:ℝ)| ≤ 12)
  have he : Twin δ 1 (fun b _ => ep b) x y := Cap75.Twin.constant t.nonneg (ep_pair.enlarge t.err)
  have h := t.py.add t.ny
  have k := ((h2.mul he t.nonneg).mul h t.nonneg).mul t.recip t.nonneg
  exact ((h.sub (h12.mul t.v t.nonneg)).add k).mono t.nonneg (by norm_num)
end Parts

private theorem same (hy : |y| ≤ 7) : Parts tiny 1 y y := by
  have yy : |y| ≤ 19 := hy.trans (by norm_num)
  exact parts (by norm_num) yy yy (by simpa only [sub_self,abs_zero] using tiny_pos.le) le_rfl

theorem pair (hy : |y| ≤ 7) : PairBound tiny G (fan true y) (fan false y) := by
  simpa only [mul_one] using (same hy).coord.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairY (hy : |y| ≤ 7) : PairBound tiny G (fanY true y) (fanY false y) := by
  simpa only [mul_one] using (same hy).slope.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairDepthY (hy : |y| ≤ 7) : PairBound tiny G (depthY true y) (depthY false y) := by
  simpa only [mul_one] using (same hy).wall.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairDepth (hy : |y| ≤ 7) : PairBound tiny G (depth true y) (depth false y) := by
  have p := (same hy).p.val
  have n := (same hy).n.val
  simp only [mul_one] at p n
  have g := p.add n
  have h0 := sum_lower true y
  have hlog : |log (plus true y+minus true y)| ≤ 20000 := by
    have hl := log_le_log (by norm_num) h0
    rw [one_div,log_inv] at hl
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hw := log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h0)
    exact abs_le.mpr ⟨by linarith only [hl,ht],by linarith only [hw,le_of_abs_le g.left]⟩
  have q2 := Cap75.PairBound.equal tiny_pos.le (by norm_num : |(2:ℝ)| ≤ 2)
  have hq := q2.mul ep_pair
  have hp := hq.mul (Cap75.PairBound.equal tiny_pos.le hlog)
  have hm : |(1+y)^3+(1-y)^3| ≤ (1000:ℝ) := by
    rw [show (1+y)^3+(1-y)^3=2+6*y^2 by ring,abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at h
    linarith only [h]
  have hd := (g.sub ((Cap75.PairBound.equal tiny_pos.le hm).add hq)).add hp
  simpa only [depth,show ep false=0 from rfl,mul_zero,zero_mul] using
    (hd.mono tiny_pos.le (D:=10^45) (by norm_num)).mono tiny_pos.le (G_ge 45 (by decide))
end
end Annular75.Fan
