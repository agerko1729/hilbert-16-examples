import Quartic75.Tangency.DYForm
import Quartic75.FieldCorrection

/-! # Rotated coordinates and conic derivatives on the lower cap -/
namespace Cap75.Geom
open Quartic75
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
theorem ec : |e| ≤ 37/100 := by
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

theorem rotate (hx : |x| ≤ 1/100) (hy : |y| ≤ 26/100) :
    |Aux.U x y| ≤ 11/100 ∧ |Aux.W x y| ≤ 25/100 :=
  ⟨(minus (prod cc hx) (prod ec hy)).trans (by norm_num),
    (plus (prod ec hx) (prod cc hy)).trans (by norm_num)⟩

theorem shift_size (hu : |u| ≤ 1) (hw : |w| ≤ 1) : |Aux.shift u w| ≤ 200 :=
  (plus (prod uU hu) (prod uW hw)).trans (by norm_num)

theorem conics (hu : |u| ≤ 11/100) (hw : |w| ≤ 25/100) (hr : |r| ≤ 1/10^6) :
    9/10 ≤ Aux.Q u w ∧ Aux.Q u w ≤ 1 ∧ 15/100 ≤ sl u w r ∧ sl u w r ≤ 2 := by
  have hq := (le_abs_self _).trans (plus (sq hu) (sq hw))
  have hs := prod hr (shift_size (hu.trans (by norm_num)) (hw.trans (by norm_num)))
  have hk := abs_le.mp (minus (plus (prod pc (sq hu)) (prod qc (sq hw))) hs)
  unfold Aux.Q sl Aux.K
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hq,sq_nonneg u,sq_nonneg w,hk.1,hk.2]

theorem zi_true (x y : ℝ) : zi true (Aux.U x y) (Aux.W x y) = -2*x := by
  change -2*((c*x-e*y)*c+(e*x+c*y)*e) = _
  linear_combination (-2*x)*Chart.unit_rotation

theorem zi_false (x y : ℝ) : zi false (Aux.U x y) (Aux.W x y) = -2*y := by
  change -2*((c*x-e*y)*(-e)+(e*x+c*y)*c) = _
  linear_combination (-2*y)*Chart.unit_rotation

theorem z11 : zij true true = -2 := by
  change -2*(c*c+e*e) = _
  linear_combination -2*Chart.unit_rotation

theorem l11 : lij true true = -2*Dyadic.Contact.a := by
  change -2*(p*c*c+q*e*e) = -2*(p*c^2+q*e^2)
  ring

theorem zi_size (hu : |u| ≤ 11/100) (hw : |w| ≤ 25/100) (i : Bool) : |zi i u w| ≤ 1 :=
  (prod n2 (plus (prod hu (vi_size i)) (prod hw (vj_size i)))).trans (by norm_num)

theorem li_size (hu : |u| ≤ 11/100) (hw : |w| ≤ 25/100) (hr : |r| ≤ 1/10^6)
    (i : Bool) : |li i u w r| ≤ 7 := by
  have h := prod n2 (plus (prod (prod pc hu) (vi_size i)) (prod (prod qc hw) (vj_size i)))
  exact (plus h (prod hr (shift_size (vi_size i) (vj_size i)))).trans (by norm_num)

theorem l1_size (hu : |u| ≤ 11/100) (hw : |w| ≤ 25/100) (hr : |r| ≤ 1/10^6) :
    |li true u w r| ≤ 3 := by
  have h := prod n2 (plus (prod (prod pc hu) cc) (prod (prod qc hw) ec))
  exact (plus h (prod hr (shift_size (vi_size true) (vj_size true)))).trans (by norm_num)

theorem zij_size (i j : Bool) : |zij i j| ≤ 4 :=
  (prod n2 (plus (prod (vi_size j) (vi_size i)) (prod (vj_size j) (vj_size i)))).trans (by norm_num)

theorem lij_size (i j : Bool) : |lij i j| ≤ 30 :=
  (prod n2 (plus (prod (prod pc (vi_size j)) (vi_size i))
    (prod (prod qc (vj_size j)) (vj_size i)))).trans (by norm_num)

end
end Cap75.Geom
