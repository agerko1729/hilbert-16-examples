import Quartic75.Tangency.DYForm

/-! # Deficit and regular differential on a rescaled lower cap -/

namespace Cap75
noncomputable section
open Quartic75
set_option autoImplicit false

abbrev a := Cheb.ordinary
abbrev eps := Cheb.step
abbrev sigma := Cheb.sigma
abbrev xi := Dyadic.Contact.xi

def eta : ℝ := eps / a^2
def rho : ℝ := sigma / a^2
def tiny : ℝ := (1/10)^5000
def ep (b : Bool) := if b then eps else 0
def et (b : Bool) := if b then eta else 0
def rate (b : Bool) := if b then rho else 0

def tile (X t : ℝ) : Prop := |X| ≤ 20 ∧ |t| ≤ 10000
def point (X t : ℝ) : ℝ × ℝ := (xi+a*X, -(Data.d:ℝ)-a^2*t)
def F (b : Bool) (X t : ℝ) :=
  let x := (point X t).1
  let y := (point X t).2
  if b then Aux.fstar x y else Dyadic.ChordForm.height (Aux.U x y) (Aux.W x y)

def B (b : Bool) (X t : ℝ) := (Chart.T - F b X t) / a^2
def theta (b : Bool) (x y dx dy : ℝ) :=
  if b then Aux.theta x y dx dy else
    Dyadic.ChordForm.psi x (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy)

def P (b : Bool) (X t : ℝ) := theta b (point X t).1 (point X t).2 a 0
def V (b : Bool) (X t : ℝ) := theta b (point X t).1 (point X t).2 0 (-a^2)

def d1 (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => f z y) x
def d2 (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (f x) y

theorem a_bounds : 1/10^22 < a ∧ a < 3/10^22 := by
  change 1/10^22 < Cheb.ordinary ∧ Cheb.ordinary < 3/10^22
  constructor <;> linarith only [Cheb.ordinary_bounds.1, Cheb.ordinary_bounds.2]

theorem a_pos : 0 < a := lt_trans (by positivity) a_bounds.1
theorem eps_pos : 0 < eps := Cheb.step_bounds.1
theorem sigma_pos : 0 < sigma := Cheb.sigma_bounds.1
theorem eta_pos : 0 < eta := div_pos eps_pos (pow_pos a_pos _)
theorem rho_pos : 0 < rho := div_pos sigma_pos (pow_pos a_pos _)
theorem tiny_pos : 0 < tiny := pow_pos (by norm_num) _
theorem tiny_le (n : ℕ) (hn : n ≤ 5000) : tiny ≤ 1/10^n := by
  rw [← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
theorem tiny_small : tiny ≤ 1/100 := by
  simpa only [show (10:ℝ)^2=100 by norm_num] using tiny_le 2 (by decide)
theorem tiny_bounds : 0 < tiny ∧ tiny ≤ 1/100 := ⟨tiny_pos,tiny_small⟩

theorem sigma_le : sigma ≤ eps := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := Data.parameters
  exact mul_le_of_le_one_right eps_pos.le (by exact_mod_cast h.le)
theorem eps_le_eta : eps ≤ eta := by
  have ha : a < 1 := a_bounds.2.trans (by norm_num)
  apply (le_div_iff₀ (pow_pos a_pos _)).mpr
  exact mul_le_of_le_one_right eps_pos.le (pow_le_one₀ a_pos.le ha.le)
theorem rho_le_eta : rho ≤ eta :=
  div_le_div_of_nonneg_right sigma_le (sq_nonneg _)
theorem eps_power : eps = (1/10:ℝ)^50000000 := by
  unfold eps Cheb.step Data.eps
  push_cast
  rfl
theorem eta_small : eta < tiny^100 := by
  apply (div_lt_iff₀ (pow_pos a_pos _)).mpr
  have h : (1/10:ℝ)^44 < a^2 := by
    rw [show 44=22*2 by rfl, pow_mul, one_div_pow]
    exact pow_lt_pow_left₀ a_bounds.1 (by positivity) (by decide)
  calc
    eps ≤ (1/10:ℝ)^(5000*100+44) := by
      rw [eps_power]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = tiny^100 * (1/10:ℝ)^44 := by unfold tiny; rw [pow_add, pow_mul]
    _ < _ := mul_lt_mul_of_pos_left h (pow_pos tiny_pos _)

theorem eta_bounds : 0 < eta ∧ eta ≤ tiny^100 := ⟨eta_pos,eta_small.le⟩
theorem rho_small : rho < tiny^100 := rho_le_eta.trans_lt eta_small
theorem eps_small : eps < tiny^100 := eps_le_eta.trans_lt eta_small

end
end Cap75
