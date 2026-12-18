import Quartic77.Macro.PackExact
import Quartic77.Macro.SmallMass

/-! # Integrating a dyadic polynomial with a uniform residual -/
namespace Low77.Packed
open MidChord.Poly hiding S
open Set MeasureTheory
local notation "P" => MidChord.Poly.P
set_option autoImplicit false

structure Box where
  value : ℤ
  err : ℤ

def Box.add (x y : Box) : Box := ⟨x.value+y.value,x.err+y.err⟩
def Box.neg (x : Box) : Box := ⟨-x.value,x.err⟩
def Box.Fit (b : Box) (v : ℝ) := |(S:ℝ)*v-b.value| ≤ b.err

theorem Box.Fit.add {u v : ℝ} {a b : Box} (h : a.Fit u) (g : b.Fit v) :
    (a.add b).Fit (u+v) := by
  simp only [Fit,Box.add,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h g)

theorem Box.Fit.neg {u : ℝ} {a : Box} (h : a.Fit u) : a.neg.Fit (-u) := by
  unfold Fit Box.neg
  rwa [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]

def anti : ℤ → P → P
  | _, [] => []
  | n, h::l => h/n :: anti (n+1) l

def prim (p : P) := 0 :: anti 1 p
def rest (p : P) := plus p (scale (-1) (MidChord.Poly.diff (prim p)))
def quad (a : Model) : Box :=
  if 4*a.mass < B then
    let p := a.decode
    let f := prim p
    ⟨atZ f 1 - atZ f (-1),2*(a.err+wt (rest p))⟩
  else ⟨0,2*a.size⟩

noncomputable section
variable {f : ℝ → ℝ} {a : Model}

theorem quad_fit (hc : IntervalIntegrable f volume (-1) 1)
    (h : ∀ t, |t| ≤ 1 → Model.Fits t a (f t)) :
    (quad a).Fit (∫ t in (-1:ℝ)..1, f t) := by
  unfold quad
  split_ifs with hm
  · let p := a.decode
    let q := prim p
    let g := ev (MidChord.Poly.diff q)
    have hg : Continuous g := continuous_iff_continuousAt.mpr
      (fun t => (ev_der _ t).continuousAt)
    have he : (∫ t in (-1:ℝ)..1, g t) = ev q 1 - ev q (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ev_der q t) (hg.intervalIntegrable _ _)
    have hd := Mid.int_diff (f:=fun t => (S:ℝ)*f t) (g:=g) (M:=(a.err:ℝ)+wt (rest p))
      (show (-1:ℝ) ≤ 1 by norm_num) (hc.const_mul (S:ℝ)) (hg.intervalIntegrable _ _) (by
        intro s hs
        have ht : |s| ≤ 1 := abs_le.mpr hs
        have ha := (h s ht).decoded hm
        have hb := bound (rest p) ht
        rw [rest,ev_plus,ev_scale,Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] at hb
        change |(S:ℝ)*f s - g s| ≤ _
        exact (abs_sub_le _ (ev p s) _).trans (add_le_add ha hb))
    have hh (k : ℤ) := atZ_ev q k
    have h₁ : ev q 1 = atZ q 1 := by simpa only [Int.cast_one] using hh 1
    have h₂ : ev q (-1) = atZ q (-1) := by simpa only [Int.cast_neg,Int.cast_one] using hh (-1)
    rw [intervalIntegral.integral_const_mul,he,h₁,h₂] at hd
    change |(S:ℝ)*_ - (atZ q 1-atZ q (-1):ℤ)| ≤ (2*(a.err+wt (rest p)):ℤ)
    push_cast
    linarith only [hd]
  · have hd := Mid.integral_bound (f:=fun t => (S:ℝ)*f t) (M:=(a.size:ℝ))
      (show (-1:ℝ) ≤ 1 by norm_num) (by
        intro s hs
        have ht : |s| ≤ 1 := abs_le.mpr hs
        obtain ⟨p,hp⟩ := h s ht
        exact hp.size ht)
    rw [intervalIntegral.integral_const_mul] at hd
    unfold Box.Fit
    push_cast
    rw [sub_zero]
    linarith only [hd]

end
end Low77.Packed
