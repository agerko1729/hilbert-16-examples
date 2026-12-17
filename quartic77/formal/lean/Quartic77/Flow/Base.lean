import Quartic77.Flow.Bounds

/-! # Nominal and actual forms at the fixed coefficients -/

namespace Cap77
open Quartic77.Fixed
noncomputable section

abbrev eps := (Data.eps : ℝ)
abbrev sigma := Aux.sigma
abbrev xi := Quartic77.Fixed.Dyadic.Contact.xi
def ep (b : Bool) := if b then eps else 0
def a : ℝ := 1
def rho := sigma/a^2
theorem a_pos : 0 < a := by norm_num [a]

theorem eps_pos : 0 < eps := by
  change 0 < (Quartic77.Input.eps:ℝ)
  exact_mod_cast Quartic77.Concrete.eps_pos
theorem sigma_pos : 0 < sigma := by
  apply mul_pos eps_pos
  have h : 0 < Data.gamma := by linarith only [Data.gamma_bounds.1]
  exact_mod_cast h
theorem sigma_le : sigma ≤ eps :=
  mul_le_of_le_one_right eps_pos.le (by exact_mod_cast Data.gamma_bounds.2.le)
theorem eps_power : eps = (1/10:ℝ)^125000000 := by
  change (Quartic77.Input.eps : ℝ) = _
  rw [Quartic77.Concrete.eps_eq]
  push_cast
  rfl

def theta (b : Bool) (x y dx dy : ℝ) :=
  if b then Aux.theta x y dx dy else
    Quartic77.Fixed.Dyadic.ChordForm.psi x (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy)

end
end Cap77

namespace Cap77.Geom
open Quartic77.Fixed
noncomputable section

local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "nu" => (Data.nu:ℝ)

def vi (i : Bool) : ℝ := if i then c else -e
def vj (i : Bool) : ℝ := if i then e else c
def sl (u w r : ℝ) : ℝ := Aux.K u w + r * Aux.shift u w
def zi (i : Bool) (u w : ℝ) : ℝ := Aux.dQ u w (vi i) (vj i)
def li (i : Bool) (u w r : ℝ) : ℝ :=
  Aux.dK u w (vi i) (vj i) + r * Aux.shift (vi i) (vj i)
def zij (i j : Bool) : ℝ := zi i (vi j) (vj j)
def lij (i j : Bool) : ℝ := Aux.dK (vi j) (vj j) (vi i) (vj i)

theorem pc : |p| ≤ 11/10 := by
  rw [abs_of_pos (by linarith only [Chart.p_bounds.1])]
  exact Chart.p_bounds.2.le
theorem qc : |q| ≤ 13 := by
  rw [abs_of_pos (by linarith only [Chart.q_bounds.1])]
  linarith only [Chart.q_bounds.2]
theorem cc : |c| ≤ 94/100 := by
  rw [abs_of_pos (by linarith only [Chart.rotation_bounds.1])]
  exact Chart.rotation_bounds.2.1.le
theorem ec : |e| ≤ 36/100 := by
  rw [abs_of_pos (by linarith only [Chart.rotation_bounds.2.2.1])]
  exact Chart.rotation_bounds.2.2.2.le
theorem uU : |(Data.uU : ℝ)| ≤ 100 := by exact_mod_cast Data.uU_size
theorem uW : |(Data.uW : ℝ)| ≤ 100 := by exact_mod_cast Data.uW_size
theorem nu_eq : nu = 1/Chart.m := by simp only [Data.nu,Chart.m,Rat.cast_div,Rat.cast_one]
theorem npos : 0 < nu := by rw [nu_eq]; exact one_div_pos.mpr Chart.m_pos
theorem nc : |nu| ≤ 2/1000 := by
  rw [abs_of_pos npos,nu_eq,div_le_iff₀ Chart.m_pos]
  linarith only [Chart.m_bounds.1]

theorem vi_size (i : Bool) : |vi i| ≤ 1 := by
  cases i
  · exact (abs_neg _).le.trans (ec.trans (by norm_num))
  · exact cc.trans (by norm_num)
theorem vj_size (i : Bool) : |vj i| ≤ 1 := by
  cases i
  · exact cc.trans (by norm_num)
  · exact ec.trans (by norm_num)

variable {x y u w r s t : ℝ}

theorem plus (h : |x| ≤ s) (g : |y| ≤ t) : |x+y| ≤ s+t :=
  (abs_add_le _ _).trans (add_le_add h g)
theorem minus (h : |x| ≤ s) (g : |y| ≤ t) : |x-y| ≤ s+t :=
  (abs_sub _ _).trans (add_le_add h g)
theorem prod (h : |x| ≤ s) (g : |y| ≤ t) : |x*y| ≤ s*t := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)
theorem sq (h : |x| ≤ s) : |x^2| ≤ s^2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2
theorem divide (h : |x| ≤ s) (g : t ≤ y) (ht : 0 < t) : |x/y| ≤ s/t := by
  rw [abs_div,abs_of_pos (ht.trans_le g)]
  exact div_le_div₀ ((abs_nonneg _).trans h) h ht g
theorem n2 : |(-2:ℝ)| ≤ 2 := by norm_num

theorem zi_true (x y : ℝ) : zi true (Aux.U x y) (Aux.W x y) = -2*x := by
  change -2*((c*x-e*y)*c+(e*x+c*y)*e) = _
  linear_combination (-2*x)*Chart.unit_rotation

theorem zi_false (x y : ℝ) : zi false (Aux.U x y) (Aux.W x y) = -2*y := by
  change -2*((c*x-e*y)*(-e)+(e*x+c*y)*c) = _
  linear_combination (-2*y)*Chart.unit_rotation

end
end Cap77.Geom

namespace Cap77.Form
open Quartic77.Fixed Cap77.Geom
noncomputable section
theorem t0_size : |(Data.t0:ℝ)| ≤ 6 := by exact_mod_cast Data.t0_size
theorem t1_size : |(Data.t1:ℝ)| ≤ 6 := by exact_mod_cast Data.t1_size
theorem t3_size : |(Data.t3:ℝ)| ≤ 6 := by exact_mod_cast Data.t3_size
theorem t5_size : |(Data.t5:ℝ)| ≤ 6 := by exact_mod_cast Data.t5_size
theorem gamma_size : |(Data.gamma:ℝ)| ≤ 1 := by exact_mod_cast Data.gamma_size

theorem T_size {x : ℝ} (h : |x| ≤ 1) : |Aux.T x| ≤ 24 := by
  have hp (n : ℕ) : |x^n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  exact (plus (plus (plus t0_size (prod t1_size h))
    (prod t3_size (hp 3))) (prod t5_size (hp 5))).trans (by norm_num)

end
end Cap77.Form
namespace Cap77
open Quartic77.Fixed
noncomputable section

/-- Algebraic equivalence of the original and reduced equations. -/
theorem alpha_eq (x y dx dy : ℝ)
    (hz : Chart.Q x y ≠ 0) (hk : Chart.Kstar x y ≠ 0) (ht : Aux.thetaDen x y ≠ 0) :
    Aux.alpha x y dx dy = Aux.thetaDen x y *
      (Aux.dfstar x y dx dy + (Data.eps:ℝ)*(dy/Aux.L y) - Aux.sigma*Aux.theta x y dx dy) := by
  have h₁ : Chart.Q x y * Chart.Kstar x y * Aux.dfstar x y dx dy =
      Chart.Kstar x y * Aux.dQ (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) +
      (Data.nu:ℝ)*Chart.Q x y *
        Aux.dKstar (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) := by
    unfold Chart.Q Chart.Kstar Aux.dfstar at *
    field_simp
  have h₂ : Aux.thetaDen x y * Aux.theta x y dx dy =
      Aux.omegaStar (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) +
        (Data.eps:ℝ) * Aux.b x * dx - Aux.T x * Aux.dfstar x y dx dy := by
    rw [Aux.theta, mul_div_cancel₀ _ ht]
  dsimp only [Chart.Q,Chart.Kstar,Aux.alpha,Aux.thetaDen] at h₁ h₂ ⊢
  linear_combination -h₁ + Aux.sigma * h₂

theorem theta_linear (x y i j k l c d : ℝ) :
    Aux.theta x y (c*i+d*k) (c*j+d*l) =
      c * Aux.theta x y i j + d * Aux.theta x y k l := by
  unfold Aux.theta Aux.dfstar
  generalize Aux.U x y = u, Aux.W x y = w
  simp only [Aux.U,Aux.W,Aux.omegaStar,Aux.omega,Aux.correction,Aux.dQ,
    Aux.dKstar,Aux.dK,Aux.shift]
  ring

theorem psi_linear (x u w i j k l c d : ℝ) :
    Quartic77.Fixed.Dyadic.ChordForm.psi x u w (c*i+d*k) (c*j+d*l) =
      c * Quartic77.Fixed.Dyadic.ChordForm.psi x u w i j + d * Quartic77.Fixed.Dyadic.ChordForm.psi x u w k l := by
  unfold Quartic77.Fixed.Dyadic.ChordForm.psi Quartic77.Fixed.Dyadic.ChordForm.df Aux.omega Aux.dQ Aux.dK
  ring


end
end Cap77
