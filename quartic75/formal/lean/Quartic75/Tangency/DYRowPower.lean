import Quartic75.Tangency.DYRows
import Quartic75.Tangency.DYPowers
import Quartic75.Tangency.DYLagrange

/-!
# From the scalar recurrence to the coefficient of a formal one-form

Here B₀ is the formal square root of β and y is the inverse parameter.
Only terms through degree 2k of each input are needed in the dot product.
-/
namespace ChordFormula
noncomputable section
open PowerSeries
local notation "PS" => PowerSeries ℝ
local notation "diff" => PowerSeries.derivative ℝ

private lemma slope_zero (A : PS) :
    coeff 0 (diff A * A⁻¹) = coeff 1 A / constantCoeff A := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_inv, div_eq_mul_inv,
    ← coeff_zero_eq_constantCoeff, coeff_derivative]
  simp

private lemma slope_negative (A : PS) (h₀ : 0 < constantCoeff A) (h₂ : coeff 2 A < 0) :
    coeff 1 (diff A * A⁻¹) < 0 := by
  rw [Quartic75.Powers.quotient_coeff _ _ h₀.ne' 1, Finset.sum_range_one,
    coeff_derivative, zero_add, tsub_self, slope_zero, coeff_zero_eq_constantCoeff]
  apply div_neg_of_neg_of_pos _ h₀
  have ht : 0 ≤ coeff 1 A * (coeff 1 A / constantCoeff A) := by
    rw [← mul_div_assoc]
    exact div_nonneg (mul_self_nonneg _) h₀.le
  have ha : coeff (1+1) A * ((1:ℝ)+1) < 0 :=
    mul_neg_of_neg_of_pos h₂ (by norm_num)
  simpa using sub_neg.mpr (lt_of_lt_of_le ha ht)

/-- Divide the vanishing height deficit by X², given the derivative of the height. -/
def deficit (g : PS) : PS := mk (fun i => -coeff (i+1) g / ((i:ℝ)+2))

theorem deficit_derivative (g : PS) (hg : coeff 0 g = 0) (b : ℝ) :
    diff (C b - PowerSeries.X^2 * deficit g) = g := by
  ext n
  rw [coeff_derivative, map_sub, coeff_succ_C, zero_sub]
  cases n with
  | zero => simp [coeff_X_pow_mul', hg]
  | succ i =>
    rw [show i.succ+1 = i+2 by omega, coeff_X_pow_mul, deficit, coeff_mk, Nat.cast_succ,
      show (i:ℝ)+1+1=(i:ℝ)+2 by ring, neg_div, neg_neg, div_mul_cancel₀ _ (by positivity)]

/-- Logarithmic derivative of the wall level, in powers of distance from contact. -/
def wallSlope : PS := diff (toSeries Q) * (toSeries Q)⁻¹ +
  C m.val⁻¹ * (diff (toSeries K) * (toSeries K)⁻¹)

def wallBeta : PS := deficit wallSlope

def wallHeight : PS := C Quartic75.Chart.T - PowerSeries.X^2 * wallBeta

private lemma coeff_Q_one : coeff 1 (toSeries Q) = -2 * Dyadic.Contact.xi := by
  rw [toSeries, coeff_mk]
  change ((-2:Term)*x).val = _
  simp [x]

private lemma coeff_Q_two : coeff 2 (toSeries Q) = -1 := by
  rw [toSeries, coeff_mk]
  change (-1:Term).val = _
  simp

private lemma coeff_K_one : coeff 1 (toSeries K) =
    2 * (Dyadic.Contact.b - Dyadic.Contact.a * Dyadic.Contact.xi) := by
  rw [toSeries, coeff_mk]
  change (2 * (-(p*c*c+q*e*e)) * x + 2*(q-p)*c*e*d).val = _
  simp only [Term.val_add, Term.val_mul, Term.val_two, Term.val_sub, Term.val_neg,
    x, Term.val_real, data_c, data_e, p, q, d, val_datum, Dyadic.Contact.a, Dyadic.Contact.b]
  ring

private lemma coeff_K_two : coeff 2 (toSeries K) = -Dyadic.Contact.a := by
  rw [toSeries, coeff_mk]
  change (-(p*c*c+q*e*e)).val = _
  simp only [Term.val_add, Term.val_mul, Term.val_neg,
    data_c, data_e, p, q, val_datum, Dyadic.Contact.a]
  ring

theorem wallSlope_zero : coeff 0 wallSlope = 0 := by
  rw [wallSlope, map_add, coeff_C_mul, slope_zero, slope_zero,
    coeff_Q_one, coeff_K_one, Qzero, Kzero]
  have hx := Dyadic.Contact.xi_stationary
  unfold Dyadic.Contact.R at hx
  have hm := Quartic75.Chart.m_pos
  have hq := Dyadic.Contact.xi_Q
  have hk := Dyadic.Contact.xi_K
  rw [show m.val = Quartic75.Chart.m from rfl]
  field_simp
  linear_combination 2 * hx

theorem wallHeight_derivative : diff wallHeight = wallSlope :=
  deficit_derivative wallSlope wallSlope_zero _

theorem wallBeta_pos : 0 < constantCoeff wallBeta := by
  rw [← coeff_zero_eq_constantCoeff, wallBeta, deficit, coeff_mk, zero_add,
    wallSlope, map_add, coeff_C_mul]
  have hq := slope_negative (toSeries Q) Qpos (by rw [coeff_Q_two]; norm_num)
  have hk := slope_negative (toSeries K) Kpos (by rw [coeff_K_two]; exact neg_neg_of_pos Dyadic.Contact.a_pos)
  have hm : 0 < m.val := Quartic75.Chart.m_pos
  exact div_pos (neg_pos.mpr (add_neg hq (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hk))) (by norm_num)

theorem beta_agrees (n : ℕ) : Agrees (beta n) wallBeta n := by
  have hq := (toSeries_agrees Q (n+1+1)).deriv.quotient
    (toSeries_agrees Q (n+1)) Qpos.ne'
  have hk := (toSeries_agrees K (n+1+1)).deriv.quotient
    (toSeries_agrees K (n+1)) Kpos.ne'
  have hr := hq.add (hk.times m.inv)
  intro i hi
  rw [beta, atD_tab _ hi, Term.val_divide, Term.val_neg, hr (i+1) (by omega),
    wallBeta, deficit, coeff_mk, Nat.cast_add, Nat.cast_ofNat]
  rfl

/-- The positive square root and its local parameter have formal inverses. -/
def wallRoot : PS := (Quartic75.Powers.exists_sqrt wallBeta wallBeta_pos).exists.choose

theorem wallRoot_ok : 0 < constantCoeff wallRoot ∧ wallRoot^2 = wallBeta :=
  (Quartic75.Powers.exists_sqrt wallBeta wallBeta_pos).exists.choose_spec

def wallY : PS :=
  (Quartic75.Lagrange.parameter_invertible wallRoot wallRoot_ok.1.ne').choose

theorem wallY_ok : constantCoeff wallY = 0 ∧
    wallY.subst (PowerSeries.X * wallRoot) = PowerSeries.X ∧
    (PowerSeries.X * wallRoot).subst wallY = PowerSeries.X :=
  (Quartic75.Lagrange.parameter_invertible wallRoot wallRoot_ok.1.ne').choose_spec

theorem wallHeight_inverse : wallHeight.subst wallY = C Quartic75.Chart.T - PowerSeries.X^2 := by
  have hs : HasSubst wallY := HasSubst.of_constantCoeff_zero' wallY_ok.1
  rw [wallHeight, ← wallRoot_ok.2, ← mul_pow, subst_sub hs, subst_C, subst_pow hs,
    wallY_ok.2.2]
  rfl

private lemma val_iterMul (a b : Term) (k : ℕ) :
    ((List.range k).foldl (fun x _ => x * b) a).val = a.val * b.val ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Term.val_mul, ih, pow_succ, mul_assoc]

theorem P_agrees (B₀ : PS) (hb : 0 < constantCoeff B₀) (k : ℕ)
    (hf : Agrees (beta (2*k+1)) (B₀^2) (2*k+1)) :
    Agrees (P k) (B₀⁻¹^(2*k+1)) (2*k+1) := by
  have hf₀ := hf 0 (by omega)
  unfold Agrees P
  apply byOrder_match
  intro h hn r hr
  by_cases hh : h = 0
  · subst h
    simp only [↓reduceIte, val_iterMul, Term.val_inv]
    change (Real.sqrt (atD (beta (2*k+1)) 0).val)⁻¹ *
      (atD (beta (2*k+1)) 0).val⁻¹^k = _
    rw [hf₀, Quartic75.Powers.power_initial B₀ hb k]
  · simp only [hh, ↓reduceIte, Term.val_divide, val_sumN, Term.val_mul, Term.val_inv]
    rw [Quartic75.Powers.power_coeff B₀ hb.ne' k h hh]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hf₀, hf (i+1) (by omega), hr (h-(i+1)) (by omega)]
    simp [Term.val]

theorem dot_eq_coeff (B₀ H : PS) (hb : 0 < constantCoeff B₀) (k : ℕ)
    (hf : Agrees (beta (2*k+1)) (B₀^2) (2*k+1))
    (w : Row) (hw : Agrees w H (2*k+1)) :
    (dot k w).val = coeff (2*k) (H * B₀⁻¹^(2*k+1)) := by
  rw [dot, val_sumN, Quartic75.Powers.convolution]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Term.val_mul, (P_agrees B₀ hb k hf) (2*k-i) (by omega), hw i hi, mul_comm]

theorem dot_inverse (B₀ H y : PS) (hb : 0 < constantCoeff B₀)
    (hy : constantCoeff y = 0) (hi : y.subst (PowerSeries.X * B₀) = PowerSeries.X)
    (k : ℕ) (hf : Agrees (beta (2*k+1)) (B₀^2) (2*k+1))
    (w : Row) (hw : Agrees w H (2*k+1)) :
    (dot k w).val = coeff (2*k) (H.subst y * diff y) := by
  rw [Quartic75.Lagrange.inverse_formula B₀ H y hb.ne' hy hi]
  exact dot_eq_coeff B₀ H hb k hf w hw

theorem dot_power (k : ℕ) (w : Row) (H : PS) (hw : Agrees w H (2*k+1)) :
    (dot k w).val = coeff (2*k) (H * wallRoot⁻¹^(2*k+1)) :=
  dot_eq_coeff wallRoot H wallRoot_ok.1 k (by rw [wallRoot_ok.2]; exact beta_agrees _) w hw

theorem dot_coeff (k : ℕ) (w : Row) (H : PS) (hw : Agrees w H (2*k+1)) :
    (dot k w).val = coeff (2*k) (H.subst wallY * diff wallY) := by
  rw [Quartic75.Lagrange.inverse_formula wallRoot H wallY wallRoot_ok.1.ne'
    wallY_ok.1 wallY_ok.2.1]
  exact dot_power k w H hw


end
end ChordFormula
