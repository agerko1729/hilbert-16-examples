import Quartic75.Center.WCDensityRule
import Quartic75.Center.WCDensityR

/-! # Integral error accumulated over wall and arc panels -/
namespace WideChord
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false

variable {l r b ki kf t v : ℝ} {pr : ℝ → ℝ} {n : ℕ}

private theorem den_lower {x : ℝ} (hx : x ∈ domain) : 1/10^8 ≤ den x := by
  have hq := pow_le_pow_left₀ (by norm_num) (Q_bounds hx).1 2
  have hk := pow_le_pow_left₀ (by norm_num) (K_bounds hx).1 2
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  unfold den
  calc
    1/10^8 = 1*(1/100:ℝ)^2*(1/100)^2 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul hm hq (by norm_num) Chart.m_pos.le)
      hk (by norm_num) (mul_nonneg Chart.m_pos.le (sq_nonneg _))

theorem WallPanel.r_error (p : WallPanel l r pr) (hl : l ∈ domain) (hr : r ∈ domain)
    (ht : t ∈ Icc (-1:ℝ) 1) : |pr t - d l r * wall (X l r t)| ≤ 10^8*tol := by
  let x := X l r t
  have hx : x ∈ domain := ordConnected_Ioo.out hl hr (X_mem p.le ht)
  have hd := den_lower hx
  have hn : 0 < den x := lt_of_lt_of_le (by norm_num) hd
  have hi : den x * (pr t - d l r * wall x) = den x * pr t - d l r * num x := by
    unfold wall
    field_simp
  have he : |den x * pr t - d l r * num x| ≤ tol := p.r_res t ht
  rw [← hi, abs_mul, abs_of_pos hn] at he
  change |pr t - d l r * wall x| ≤ _
  linarith only [he, mul_le_mul_of_nonneg_right hd (abs_nonneg (pr t - d l r * wall x))]

theorem WSum.bound (p : WSum n l r v) (hl : l ∈ domain) (hr : r ∈ domain) :
    |(∫ x in l..r, wall x) - v| ≤ (n:ℝ)*(10^9*tol) := by
  induction p with
  | one p =>
    have h := panel_error p.le p.cr (wall_cont.mono (ordConnected_Ioo.out hl hr))
      (fun _ ht => p.r_error hl hr ht)
    rw [Nat.cast_one, one_mul]
    linarith only [h, tol_pos]
  | add p q ih ih' =>
    have hm := ordConnected_Ioo.out hl hr ⟨p.le, q.le⟩
    exact panels_add (wall_cont.mono (ordConnected_Ioo.uIcc_subset hl hm)).intervalIntegrable
      (wall_cont.mono (ordConnected_Ioo.uIcc_subset hm hr)).intervalIntegrable
      (ih hl hm) (ih' hm hr)

/-- The budget includes the initial marker error and the allowed
increase over all remaining panels. It bounds the error at every
intermediate endpoint regardless of how the additions are grouped. -/
theorem ASum.bound (p : ASum n l r ki kf v) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span)
    (hi : carry b l ki + (n:ℝ)*(10^5*tol) ≤ 10^7*tol) :
    |(∫ z in l..r, arc z b) - v| ≤ (n:ℝ)*(10^30*tol) := by
  have hc := arc_cont hb
  induction p with
  | @one l r ki kf pk pu pw pr p =>
    rw [Nat.cast_one, one_mul] at hi ⊢
    have hk : carry b l ki ≤ 10^7*tol := by linarith only [hi, tol_pos]
    have h := panel_error p.le p.cr (hc.mono (ordConnected_Ioo.out hl hr))
      (fun _ ht => p.r_error hb hl hr ht hk)
    linarith only [h, tol_pos]
  | @add n m l c r ki kc kf v w p q ih ih' =>
    have hm := ordConnected_Ioo.out hl hr ⟨p.le, q.le⟩
    rw [Nat.cast_add, add_mul] at hi
    have h0 : 0 ≤ (m:ℝ)*(10^5*tol) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) tol_pos.le)
    have h₁ : carry b l ki + (n:ℝ)*(10^5*tol) ≤ 10^7*tol := by linarith only [hi,h0]
    have h₂ : carry b c kc + (m:ℝ)*(10^5*tol) ≤ 10^7*tol := by
      linarith only [hi,p.carry_bound hb hl hm]
    exact panels_add (hc.mono (ordConnected_Ioo.uIcc_subset hl hm)).intervalIntegrable
      (hc.mono (ordConnected_Ioo.uIcc_subset hm hr)).intervalIntegrable
      (ih hl hm h₁) (ih' hm hr h₂)

#print axioms WSum.bound
#print axioms ASum.bound

end
end WideChord
