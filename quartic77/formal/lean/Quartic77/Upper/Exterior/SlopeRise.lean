import Quartic77.Upper.Exterior.SlopeGate
import Quartic77.Upper.Exterior.Capture
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative variation across a possible reversal

On a long enough preceding stretch the return period moves away
from zero. This excludes a near-zero even during a short reversal
of its derivative.
-/
namespace Lower77.Rise
open Quartic77.Fixed Set Box.Gate
noncomputable section
set_option autoImplicit false
variable {F x y t s e : ℝ} {i : Bool}
local notation "m" => Chart.m
local notation "I" => Peak77.Scalar.strip false

def dev := 1/Center77.G
def E (x : ℝ) := Real.exp (m*x)
def slope (i : Bool) (F : ℝ) := orient i (S F (Z F))
def signal (i : Bool) (F : ℝ) := orient i (test F)
def val (i : Bool) (e F : ℝ) := E F*(signal i F+e)

theorem dev_pos : 0 < dev := one_div_pos.mpr Center77.G_pos
theorem dev_small : dev ≤ place 1 := by
  have hh := Center77.G_ge 16 (by decide)
  unfold dev place Quartic77.Packed.real
  rw [Int.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  exact (by norm_num : (2:ℝ)^50 ≤ 10^16).trans hh

theorem E_pos (x : ℝ) : 0 < E x := Real.exp_pos _
theorem E_inc (h : x ≤ y) : E x ≤ E y := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h Chart.m_pos.le)
theorem E_triple (h : m*(y-x) ≤ 1) : E y ≤ 3*E x := by
  have he := (Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le
  rw [mul_sub,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at he
  exact he

theorem within (hx : h x ∈ I) (hy : h y ∈ I) (ht : t ∈ Icc x y) : h t ∈ I := by
  exact ⟨hy.1.trans_le (sub_le_sub_left ht.2 _), (sub_le_sub_left ht.1 _).trans_lt hx.2⟩

theorem deriv_val (i : Bool) (e : ℝ) (hf : h F ∈ I) :
    HasDerivAt (val i e) (m*E F*(slope i F+e)) F := by
  obtain ⟨ht,hs⟩ := nearby hf
  have hd := ht.test_der hs ht.markZ.inside
  have he := (hasDerivAt_const_mul m (x:=F)).exp
  cases i
  · apply (he.mul (hd.neg.add_const e)).congr_deriv
    simp only [slope,orient,E,Bool.false_eq_true,if_false,Pi.neg_apply]; ring
  · apply (he.mul (hd.add_const e)).congr_deriv
    simp only [slope,orient,E,if_true]; ring

theorem growth (hx : h x ∈ I) (hy : h y ∈ I) (ho : x ≤ y)
    (hd : ∀ t ∈ Icc x y, s ≤ m*E t*(slope i t+e)) :
    s*(y-x) ≤ val i e y-val i e x := by
  rcases ho.eq_or_lt with rfl|ho
  · simp
  have der {t : ℝ} (ht : t ∈ Icc x y) := deriv_val i e (within hx hy ht)
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (val i e) ho
    (fun _ hv => (der hv).continuousAt.continuousWithinAt)
    (fun _ hv => (der (Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt)
  have hv := Ioo_subset_Icc_self ht
  have hu := hd t hv
  rw [←(der hv).deriv,he,le_div_iff₀ (sub_pos.mpr ho)] at hu
  exact hu

theorem increasing (hx : h x ∈ I) (hy : h y ∈ I) (ho : x ≤ y)
    (hd : ∀ t ∈ Icc x y, dev ≤ slope i t) (he : -dev ≤ e) :
    val i e x ≤ val i e y := by
  have hh := growth hx hy ho (s:=0) (i:=i) (e:=e) (fun t ht =>
    mul_nonneg (mul_nonneg Chart.m_pos.le (E_pos _).le) (by linarith only [he,hd t ht]))
  linarith only [hh]

theorem signed (i : Bool) (F : ℝ) : |signal i F| = |test F| := by
  cases i <;> simp [signal,orient]

theorem distant_pos (h : 0 < val i (-dev) F) : dev < |test F| := by
  have hp := pos_of_mul_pos_right h (E_pos F).le
  linarith only [hp,le_abs_self (signal i F),signed i F]

theorem distant_neg (h : val i dev F < 0) : dev < |test F| := by
  have hp := neg_of_mul_neg_right h (E_pos F).le
  linarith only [hp,neg_le_abs (signal i F),signed i F]

theorem reversal {a b c d k : ℝ} (ha : h a ∈ I) (hf : h F ∈ I)
    (hab : a ≤ b) (hbc : b ≤ c) (hcf : c ≤ F) (hfd : F ≤ d)
    (hn : m*(d-a) ≤ 1) (hl : 6*(d-c) ≤ b-a) (hk : dev ≤ k)
    (hr : ∀ t ∈ Icc a b, 2*k ≤ slope i t)
    (hm : ∀ t ∈ Icc b c, dev ≤ slope i t)
    (hd : ∀ t ∈ Icc c F, -k ≤ slope i t) (h₀ : 0 < val i (-dev) a) :
    dev < |test F| := by
  have kp := dev_pos.le.trans hk
  have hb := within ha hf ⟨hab,hbc.trans hcf⟩
  have hc := within ha hf ⟨hab.trans hbc,hcf⟩
  let p := m*E a*k
  have hp : 0 ≤ p := mul_nonneg (mul_nonneg Chart.m_pos.le (E_pos a).le) kp
  have h₁ := growth ha hb hab (s:=p) (i:=i) (e:= -dev) (fun t ht => by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (E_inc ht.1) Chart.m_pos.le) _
      kp (mul_nonneg Chart.m_pos.le (E_pos _).le)
    linarith only [hr t ht,hk])
  have h₂ := increasing hb hc hbc hm le_rfl
  have h₃ := growth hc hf hcf (s:= -6*p) (i:=i) (e:= -dev) (fun t ht => by
    have hE := (E_inc (ht.2.trans hfd)).trans (E_triple hn)
    have hh : -(2*k) ≤ slope i t + -dev := by linarith only [hd t ht,hk]
    unfold p
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg Chart.m_pos.le (E_pos t).le),
      mul_le_mul_of_nonneg_left hE (mul_nonneg Chart.m_pos.le kp)])
  apply distant_pos (i:=i)
  linarith only [h₁,h₂,h₃,h₀,mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hfd hp]

end
end Lower77.Rise
