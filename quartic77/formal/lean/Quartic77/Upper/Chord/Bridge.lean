import Quartic77.Upper.Chord.Inner
import Quartic77.Upper.Chord.Scale

/-! # A test of the chord slope between the two small scales -/
namespace Quartic77.Chord.Exact
open Tangency.IntPoly Set Center77.Nominal Fixed Fixed.Dyadic
noncomputable section
set_option exponentiation.threshold 512

def threshold (n : ℤ) : ℝ := (n:ℝ)/10^18
def score (up : Bool) (n : ℤ) := Row.plus (Row.scale (direction up*10^8) Proposal.row0.tail) [-n]

theorem grad_eq (x : ℝ) : grad x = 10^8 * eval Proposal.row0.tail |u x| / 10^380 := by
  have hh : Row.squeeze (-1) 1 1 Proposal.row0.tail = Proposal.row0.tail := by decide +kernel
  have he := congrArg (fun p => eval p (u x)) hh
  dsimp only at he
  rw [Row.eval_squeeze _ _ _ _ _ (by norm_num)] at he
  simp only [Int.cast_one,Int.cast_neg,one_pow,one_mul,div_one,neg_one_mul] at he
  have ht : eval Proposal.row0.tail |u x| = eval Proposal.row0.tail (u x) := by
    rcases le_total 0 (u x) with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,he]
  rw [ht,show Proposal.row0.tail = coeff::rest from rfl,eval]
  unfold grad
  ring

structure Segment (up short : Bool) (l r a d n : ℤ) : Prop where
  lower : rad short ^ 2 ≤ threshold l
  upper : threshold r < rad short
  inside : (a:ℝ)/10^10 ≤ 10^8*((95/100)*threshold l - rad short^2)
  box : 10^8*threshold r ≤ 1/(d:ℝ)
  positive : 0 < d
  check : Ray.check a r (10^10) (score up n)
  err : allowance d ≤ n

variable {up short : Bool} {l r a d n : ℤ} {x t : ℝ}

theorem Segment.grad_bound (p : Segment up short l r a d n) (hr : Radius short t)
    (hl : threshold l ≤ t) (hu : t ≤ threshold r) (hx : x ∈ Icc (L (t^2)) (R (t^2)))
    (he : Contact.height x = Chart.T-t^2) :
    (n:ℝ)/10^380 ≤ (direction up:ℝ)*grad x := by
  have hb := (abs_le.mp (position hr.pos ((hr.span hx).trans hr.hi.le) he)).1
  have hk : (95/100:ℝ) ≤ κ := by norm_num [κ,kn]
  have hz : (95/100:ℝ)*threshold l ≤ κ*t := by
    linarith only [hl,mul_le_mul_of_nonneg_right hk hr.pos.le]
  have ma : (a:ℝ)/10^10 ≤ |u x| := by
    rw [show u x = 10^8*(x-ξ) from rfl,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^8)]
    linarith only [hb,hz,p.inside]
  have mb : |u x| ≤ (r:ℝ)/10^10 := by
    unfold threshold at hu
    linarith only [hr.spanU hx,hu]
  have h := p.check.holds (x:=|u x|) (by rw [Int.cast_pow,Int.cast_ofNat]; exact ma)
    (by rw [Int.cast_pow,Int.cast_ofNat]; exact mb)
  rw [score,Row.plus_eval,Row.scale_eval,eval,eval] at h
  push_cast at h
  rw [grad_eq]
  linarith only [h]

theorem Segment.cert (p : Segment up short l r a d n) (hl : threshold l ≤ t) (hu : t ≤ threshold r) :
    (direction up:ℝ)*deriv test (t^2) ≤ 0 := by
  have h : Radius short t := ⟨p.lower.trans hl,hu.trans_lt p.upper⟩
  have e := (endpoints h.mem).contacts
  have hw (x : ℝ) := h.error (x:=x) p.positive ((mul_le_mul_of_nonneg_left hu (by positivity)).trans p.box)
  let N : ℝ := n/10^380
  have h₀ : (allowance d:ℝ)/10^380 ≤ N :=
    div_le_div_of_nonneg_right (by exact_mod_cast p.err) (by positivity)
  have hs := slope_radius h.mem (fun _ hx => (hw _ hx).trans h₀)
  rw [wall_grad,wall_grad] at hs
  have ha := p.grad_bound h hl hu ⟨le_rfl,e.ab.le⟩ e.left
  have hb := p.grad_bound h hl hu ⟨e.ab.le,le_rfl⟩ e.right
  have h₁ := mul_le_mul_of_nonpos_left ha (sub_nonpos.mpr e.a_lt.le)
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr e.b_gt.le)
  dsimp only [N] at hs
  cases up <;> simp only [direction,Bool.false_eq_true,↓reduceIte,Int.cast_neg,
    Int.cast_one,one_mul,neg_one_mul] at h₁ h₂ ⊢ <;>
      linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2,h₁,h₂]

end
end Quartic77.Chord.Exact
