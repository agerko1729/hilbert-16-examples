import Quartic77.Full.FOCompare

/-! Check positivity of the continued moment polynomial to the right
of the twentieth bracket. -/
namespace Full77.Upper
open Rescale
open MidChord.Poly (P ev plus scale ev_plus ev_scale)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option exponentiation.threshold 700

private def shiftOne : P → P
  | [] => []
  | c::p => let q := shiftOne p; plus (c::q) q

private def bottom : P → ℤ
  | [] => 0
  | c::p => c + 10^14 * min 0 (bottom p)

private def monomial (c : ℤ) : ℕ → P
  | 0 => [c]
  | n+1 => 0::monomial c n

private def residual (b : ℤ) : P :=
  plus (plus (scale (10^322*bPi) (even pCoeffs)) (scale (10^322*b) (oddPoly vCoeffs)))
    (monomial (-(bPi*bits)) 20)

private theorem plus_ok : 0 < bottom (shiftOne (residual (aPi+1))) := by decide +kernel
private theorem minus_ok : 0 < bottom (shiftOne (residual (aPi-1))) := by decide +kernel

noncomputable section
variable {x : ℝ}

private theorem ev_shift (p : P) (x : ℝ) : ev (shiftOne p) x = ev p (1+x) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [shiftOne,ev_plus,ev,ev,ih]; ring

private theorem ev_mono (c : ℤ) (n : ℕ) (x : ℝ) : ev (monomial c n) x = (c:ℝ)*x^n := by
  induction n with
  | zero => simp [monomial,ev]
  | succ n ih => rw [monomial,ev,ih,Int.cast_zero,pow_succ];ring

private theorem below (p : P) (hl : 0 ≤ x) (hr : x ≤ 10^14) : (bottom p:ℝ) ≤ ev p x := by
  induction p with
  | nil => simp [bottom,ev]
  | cons c p ih =>
    rw [bottom,Int.cast_add,Int.cast_mul,Int.cast_min,Int.cast_pow,Int.cast_ofNat,Int.cast_zero,ev]
    have h₁ := mul_le_mul_of_nonpos_right hr (min_le_left (0:ℝ) (bottom p:ℝ))
    have h₂ := mul_le_mul_of_nonneg_left ((min_le_right (0:ℝ) (bottom p:ℝ)).trans ih) hl
    linarith only [h₁,h₂]

private theorem side {b : ℤ} (hc : 0 < bottom (shiftOne (residual b)))
    (hl : 1 ≤ x) (hr : x ≤ 10^14) :
    (bPi:ℝ)*(bits:ℝ)*x^20 < 10^322*((bPi:ℝ)*ev pCoeffs (x^2)+(b:ℝ)*(x*ev vCoeffs (x^2))) := by
  have h := below (shiftOne (residual b)) (sub_nonneg.mpr hl)
    (show x-1 ≤ 10^14 by linarith only [hr])
  have hh := (Int.cast_pos.mpr hc).trans_le h
  rw [ev_shift,show 1+(x-1)=x by ring] at hh
  simp only [residual,ev_plus,ev_mono,ev_scale,ev_odd,ev_even,Int.cast_neg,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat] at hh
  linarith only [hh]

theorem continued (hl : 1 ≤ x) (hr : x ≤ 10^14) :
    x^20/10^322 < (ev pCoeffs (x^2)+Real.pi*x*ev vCoeffs (x^2))/(bits:ℝ) := by
  have h₁ : (aPi-1:ℤ) ≤ Real.pi*(bPi:ℝ) := by
    simp only [aPi,bPi,Int.cast_sub,Int.cast_ofNat,Int.cast_pow,Int.cast_one]
    linarith only [pi_lo]
  have h₂ : Real.pi*(bPi:ℝ) ≤ (aPi+1:ℤ) := by
    simp only [aPi,bPi,Int.cast_add,Int.cast_ofNat,Int.cast_pow,Int.cast_one]
    linarith only [pi_hi]
  have hb : 0 < (bPi:ℝ) := by unfold bPi; positivity
  have hs : 0 < (bits:ℝ) := by unfold bits; positivity
  apply (div_lt_div_iff₀ (by positivity) hs).2
  apply lt_of_mul_lt_mul_left _ hb.le
  rcases le_total 0 (x*ev vCoeffs (x^2)) with hv|hv
  · linarith only [side minus_ok hl hr,mul_le_mul_of_nonneg_right h₁ hv]
  · linarith only [side plus_ok hl hr,mul_le_mul_of_nonpos_right h₂ hv]

end
end Full77.Upper
