import Quartic77.Flow.Base
import Quartic75.Flow.LMStretchBounds
import Quartic75.Flow.LMTwin

/-! # Energy and regular differential inside the ellipse -/
namespace Center77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false

export Cap77 (eps sigma xi ep theta eps_pos sigma_pos sigma_le eps_power)
export Cap75 (d1 d2 FN FN₁ PairBound Twin)

abbrev eta := eps
abbrev et := ep
abbrev rho := sigma
def rate (b : Bool) := if b then rho else 0
def G : ℝ := 10^50000
def tiny : ℝ := 1 / G^240

def sgn (j : Bool) : ℝ := if j then 1 else -1
def offset (j : Bool) : ℝ := if j then 63/100 else 0
def point (j : Bool) (X t : ℝ) : ℝ × ℝ := (xi+X,-(Data.d:ℝ)+sgn j*t)
def tile (j : Bool) (X t : ℝ) : Prop := 1/G ≤ Chart.K (point j X t).1 (point j X t).2
def F (j b : Bool) (X t : ℝ) :=
  let x := (point j X t).1
  let y := (point j X t).2
  let u := Aux.U x y
  let w := Aux.W x y
  Real.log (max (1/1000) (Aux.Q u w)) +
    Real.log (max (1/G^2) (Aux.K u w + ep b * Aux.shift u w)) / Chart.m
def B (j b : Bool) (X t : ℝ) := Chart.T - F j b X t
def P (j b : Bool) (X t : ℝ) := theta b (point j X t).1 (point j X t).2 1 0
def V (j b : Bool) (X t : ℝ) := theta b (point j X t).1 (point j X t).2 0 (sgn j)

theorem G_pos : 0 < G := pow_pos (by norm_num) _
theorem G_ge (n : ℕ) (hn : n ≤ 50000) : 10^n ≤ G :=
  pow_le_pow_right₀ (by norm_num) hn
theorem G_ten : 10 ≤ G := by simpa only [pow_one] using G_ge 1 (by decide)
theorem G_one : 1 ≤ G := le_trans (by norm_num) G_ten
theorem G_mono {m n : ℕ} (h : m ≤ n) : G^m ≤ G^n := pow_le_pow_right₀ G_one h
theorem G_step {k : ℝ} (h : k ≤ G) (n : ℕ) : k*G^n ≤ G^(n+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h (pow_nonneg G_pos.le n)
theorem tiny_pos : 0 < tiny := one_div_pos.mpr (pow_pos G_pos _)
theorem suppressed {m n : ℕ} (h : m+n ≤ 240) : G^m*tiny ≤ 1/G^n := by
  unfold tiny
  rw [mul_one_div,div_le_div_iff₀ (pow_pos G_pos _) (pow_pos G_pos _),one_mul,← pow_add]
  exact G_mono h
theorem tiny_le (n : ℕ) (hn : n ≤ 50000) : tiny ≤ 1/10^n := by
  have h := suppressed (m:=0) (n:=1) (by decide)
  rw [pow_zero,one_mul,pow_one] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (G_ge n hn))
theorem tiny_small : tiny ≤ 1/100 := by
  simpa only [show (10:ℝ)^2=100 by norm_num] using tiny_le 2 (by decide)
theorem tiny_bounds : 0 < tiny ∧ tiny ≤ 1/100 := ⟨tiny_pos,tiny_small⟩
theorem eps_eq : eps = 1/G^2500 := by
  rw [eps_power,one_div_pow,G,← pow_mul]
theorem eps_small : eps < tiny^10 := by
  rw [eps_eq,tiny,one_div_pow,← pow_mul]
  apply one_div_lt_one_div_of_lt (pow_pos G_pos _)
  exact pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) G_ten) (by decide)
theorem eta_small : eta < tiny^10 := eps_small
theorem rho_small : rho < tiny^10 := sigma_le.trans_lt eps_small
theorem eta_pos : 0 < eta := eps_pos
theorem rho_pos : 0 < rho := sigma_pos

end
end Center77
