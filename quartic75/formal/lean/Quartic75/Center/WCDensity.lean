import Quartic75.Center.WCDensitySum
import Quartic75.Center.WCWall

/-!
# Certified wide chord integral

The terminal ODE marker gives a bound on the wall height discrepancy
and hence on the displacement of the approximate left contact.
This displacement changes the initial limit of the wall integral
and the final limit of the arc integral.
-/
namespace WideChord
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false

variable {a0 b W V : ℝ} {nw na : ℕ}

private theorem log_lip {x y : ℝ} (hx : 1/1000 ≤ x) (hy : 1/1000 ≤ y) :
    |Real.log x - Real.log y| ≤ 1000*|x-y| := by
  have aux {x y : ℝ} (hx : 1/1000 ≤ x) (hy : 1/1000 ≤ y) :
      Real.log x - Real.log y ≤ 1000*|x-y| := by
    have hp : 0 < x := by linarith only [hx]
    have hq : 0 < y := by linarith only [hy]
    rw [← Real.log_div hp.ne' hq.ne']
    calc
      _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/(1/1000) := div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hy
      _ = _ := by ring
  have ha := aux hy hx
  rw [abs_sub_comm y x] at ha
  exact abs_le.mpr ⟨by linarith only [ha], aux hx hy⟩

private theorem start_budget (hb : b ∈ right) (hn : na ≤ 100) :
    carry b (Q b) (K b) + (na:ℝ)*(10^5*tol) ≤ 10^7*tol := by
  have hp : (na:ℝ) ≤ 100 := by exact_mod_cast hn
  rw [carry, k_init hb, div_self (K_pos (right_sub hb)).ne', sub_self, abs_zero, zero_add]
  linarith only [mul_le_mul_of_nonneg_right hp tol_pos.le]

theorem ASum.endpoint (p : ASum na (Q b) (Q a0) (K b) (K a0) V)
    (ha : a0 ∈ left) (hb : b ∈ right) (hn : na ≤ 100) : |A b - a0| ≤ 10^13*tol := by
  have hh := (p.carry_bound hb (Q_right hb) (Q_left ha)).trans (start_budget hb hn)
  have he := carry_abs (v:=K a0) (Q_left ha) hb
  rw [abs_sub_comm] at he
  have hl := log_lip (x:=k (Q a0) b) (y:=K a0)
    (by linarith only [(k_bounds (Q_left ha) hb).1]) (by linarith only [(K_bounds (left_sub ha)).1])
  have hi : Real.log (k (Q a0) b) - Real.log (K a0) = Chart.m * (f b - f a0) := by
    rw [k, Real.log_exp]
    change _ = Chart.m * (f b - (Real.log (Q a0) + Real.log (K a0) / Chart.m))
    have hm := Chart.m_pos.ne'
    field_simp
    ring
  rw [hi, abs_mul, abs_of_pos Chart.m_pos] at hl
  have hv := left_inverse (av hb) ha
  rw [a_eq hb] at hv
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  linarith only [hh, he, hl, hv, tol_pos, mul_le_mul_of_nonneg_right hm (abs_nonneg (f b - f a0))]

private theorem shift (ha : a0 ∈ left) (hb : b ∈ right) (he : |A b - a0| ≤ 10^13*tol) :
    |I b - ((∫ x in a0..b, wall x) + (∫ z in Q b..Q a0, arc z b))| ≤ 10^35*tol := by
  have hm := av hb
  have hw {l r : ℝ} (hl : l ∈ domain) (hr : r ∈ domain) :
      IntervalIntegrable wall volume l r :=
    (wall_cont.mono (ordConnected_Ioo.uIcc_subset hl hr)).intervalIntegrable
  have hc {l r : ℝ} (hl : l ∈ span) (hr : r ∈ span) :
      IntervalIntegrable (fun z => arc z b) volume l r :=
    ((arc_cont hb).mono (ordConnected_Ioo.uIcc_subset hl hr)).intervalIntegrable
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hw (left_sub hm) (left_sub ha)) (hw (left_sub ha) (right_sub hb))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hc (Q_right hb) (Q_left ha)) (hc (Q_left ha) (Q_left hm))
  have hs : uIoc (A b) a0 ⊆ domain :=
    uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset (left_sub hm) (left_sub ha))
  have ht : uIoc (Q a0) (Q (A b)) ⊆ span :=
    uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset (Q_left ha) (Q_left hm))
  have hv : |∫ x in A b..a0, wall x| ≤ 10^20*|a0 - A b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=wall) (fun x hx => wall_bound (hs hx))
  have hu : |∫ z in Q a0..Q (A b), arc z b| ≤ 10^20*|Q (A b) - Q a0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun z => arc z b)
      (fun z hz => arc_bound (ht hz) hb)
  rw [abs_sub_comm a0] at hv
  have hd := Q_dist (left_sub hm) (left_sub ha)
  rw [I, ← h₁, ← h₂, add_sub_add_comm, add_sub_cancel_right, add_sub_cancel_left]
  exact (abs_add_le _ _).trans (by linarith only [hv, hu, hd, he, tol_pos])

/-- A certificate may split the two integrals differently.
The terminal arc marker also certifies the left wall endpoint. -/
theorem bound (ha : a0 ∈ left) (hb : b ∈ right)
    (pw : WSum nw a0 b W) (pa : ASum na (Q b) (Q a0) (K b) (K a0) V)
    (hw : nw ≤ 100) (ha' : na ≤ 100) : |I b - (W+V)| ≤ 1/10^110 := by
  have hs := shift ha hb (pa.endpoint ha hb ha')
  have h₁ := pw.bound (left_sub ha) (right_sub hb)
  have h₂ := pa.bound hb (Q_right hb) (Q_left ha) (start_budget hb ha')
  have hp : (nw:ℝ) ≤ 100 := by exact_mod_cast hw
  have hq : (na:ℝ) ≤ 100 := by exact_mod_cast ha'
  have hi := abs_sub_le (I b) ((∫ x in a0..b, wall x) + (∫ z in Q b..Q a0, arc z b)) (W+V)
  rw [add_sub_add_comm] at hi
  have he := abs_add_le ((∫ x in a0..b, wall x) - W) ((∫ z in Q b..Q a0, arc z b) - V)
  calc
    _ ≤ 10^36*tol := by
      linarith only [hi, he, hs, h₁, h₂, tol_pos,
        mul_le_mul_of_nonneg_right hp tol_pos.le, mul_le_mul_of_nonneg_right hq tol_pos.le]
    _ ≤ _ := by norm_num [tol]

#print axioms ASum.endpoint
#print axioms bound

end
end WideChord
