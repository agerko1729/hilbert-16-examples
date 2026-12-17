import Quartic77.Upper.TouchEstimate

/-! Uniform size of the two nonsingular factors of the differential. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (dec dec_pos dec_le dec_add small)
open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
theorem ep : 0 < eps := Cap77.eps_pos
theorem sp : 0 < sigma := Cap77.sigma_pos
theorem sle : sigma ≤ eps := Cap77.sigma_le
theorem es (n k : ℕ) (h : n+k ≤ 125000000) : eps*10^k ≤ dec n := by
  rw [mul_comm];exact Quartic77.Upper.Clear.esmall n k h
theorem e1 : eps ≤ 1 := by simpa [dec] using es 0 0 (by decide)
theorem two_dec {m n : ℕ} (h : n+1 ≤ m) : 2*dec m ≤ dec n :=
  (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10^1) (dec_pos _).le).trans (small h)
theorem dd {m n : ℕ} (h : n < m) : dec m < dec n := by
  linarith only [two_dec h,dec_pos m]
theorem cent {n : ℕ} (h : 2 ≤ n) : dec n ≤ 1/100 :=
  (dec_le h).trans (by norm_num [dec])
theorem eabs : |eps| ≤ eps := (abs_of_pos ep).le
theorem sabs : |sigma| ≤ eps := (abs_of_pos sp).le.trans sle

def unit (u : ℝ) := |u-1| ≤ dec 1000
theorem unit.range {u : ℝ} (hu : unit u) : 9/10 ≤ u ∧ u ≤ 2 := by
  obtain ⟨h,k⟩ := abs_le.mp (hu.trans (cent (by decide)))
  constructor <;> linarith
theorem unit.pos {u : ℝ} (hu : unit u) : 0 < u := lt_of_lt_of_le (by norm_num) hu.range.1
theorem unit.size {u : ℝ} (hu : unit u) : |u| ≤ 2 := (abs_of_pos hu.pos).le.trans hu.range.2

variable (t : ℝ) {h : ℝ} (hh : h ∈ band)
include hh
theorem ru : unit (r t h) := by
  rw [unit,r,add_sub_cancel_left]
  exact (eabs ⊗ᵦ (Bound.biasB t hh hh).fst).trans (es _ _ (by decide))
theorem bu : unit (b t h) := by
  rw [unit,b,sub_sub_cancel_left,abs_neg]
  exact (sabs ⊗ᵦ (Bound.kap t hh hh).fst).trans (es _ _ (by decide))
theorem hsize (i : Bool) : |H i t h| ≤ eps*10^140 := by
  have he : |eps| ≤ 1 := eabs.trans e1
  have ht : |v i t h+eps*P i t h| ≤ 10^140 :=
    ((Bound.bv t hh hh i).fst ⊕ᵦ he ⊗ᵦ (Bound.bP t hh hh i).fst).trans (by norm_num)
  exact sabs ⊗ᵦ ht
theorem rh : 1/2 ≤ r t h-H true t h := by
  have hg : |H true t h| ≤ 1/100 := ((hsize t hh true).trans (es 2 _ (by decide))).trans (cent le_rfl)
  linarith only [(ru t hh).range.1,(abs_le.mp hg).2]
theorem dyB (i : Bool) : |r t h*eps*ang.dy i t h| ≤ eps*10^80 := by
  refine ((ru t hh).size ⊗ᵦ eabs ⊗ᵦ (Bound.dy t hh hh i).fst).trans ?_
  rw [show 2*eps*(10:ℝ)^79 = eps*(2*10^79) by ring]
  exact mul_le_mul_of_nonneg_left (by norm_num) ep.le
theorem num_b : |N t h| ≤ dec 5000 := by
  refine ((Bound.bL t hh hh).fst ⊗ᵦ hsize t hh false ⊖ᵦ dyB t hh false).trans (?_ : _ ≤ _)
  apply le_trans _ (es 5000 150 (by decide))
  rw [show (10:ℝ)^6*(eps*10^140)+eps*10^80=eps*(10^6*10^140+10^80) by ring]
  exact mul_le_mul_of_nonneg_left (by norm_num) ep.le

end
end Full77.Touch
