import Quartic75.Flow.LMStretchAux

/-!
For scale e and ordinate t, the factors a, b and c below control the
first two derivatives. A quadratic logarithm bound suffices on both
sides of zero. No lower bound on the actual ordinate is required.
-/
namespace Cap75.Wall
noncomputable section
set_option autoImplicit false

private lemma log_sq {q : ℝ} (hq : 1 ≤ q) : (Real.log q)^2 ≤ 4*q := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hh
  have h := pow_le_pow_left₀ (Real.log_nonneg hq)
    (show Real.log q ≤ 2*Real.sqrt q by linarith) 2
  rw [mul_pow, Real.sq_sqrt hp.le] at h
  linarith

private lemma interpolate {x r d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (h3 : x^3*r ≤ d^3) : x*r ≤ d := by
  by_cases h : x ≤ d
  · exact (mul_le_of_le_one_right hx h1).trans h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  calc
    d^2*(x*r) ≤ x^2*(x*r) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd.le (le_of_not_ge h) 2) (mul_nonneg hx h0)
    _ = x^3*r := by ring
    _ ≤ d^3 := h3
    _ = d^2*d := by ring

private lemma nonneg_side {x e t d : ℝ} (he : 0 < e) (ht : 0 < t)
    (hd : 0 < d) (hd1 : d ≤ 1/10000) (hed : e ≤ d) (he3 : 4*e ≤ d^3)
    (hx : 0 ≤ x) (hx20 : x ≤ 20)
    (eq : t+e*Real.log (t/e) = x^3+e*x) :
    x^3 ≤ 2*t ∧ |t-x^3| ≤ 21*d := by
  have hq := div_pos ht he
  have h₁ : Real.log (t/e) ≤ t/e := by linarith [Real.log_le_sub_one_of_pos hq]
  have h₂ := (le_div_iff₀ he).mp h₁
  have h₃ := mul_nonneg he.le hx
  have h₄ := pow_nonneg hx 3
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  by_cases h : t ≤ e
  · constructor <;> linarith
  have hq1 : 1 ≤ t/e := (le_div_iff₀ he).mpr (by linarith)
  have hl := mul_nonneg he.le (Real.log_nonneg hq1)
  have hx' := mul_le_mul_of_nonneg_left hx20 he.le
  have ht' : t ≤ 10000 := by linarith [pow_le_pow_left₀ hx hx20 3]
  have hprod : d*t ≤ 1 := by
    linarith [mul_le_mul hd1 ht' ht.le (show (0:ℝ) ≤ 1/10000 by norm_num)]
  have hsq : (e*Real.log (t/e))^2 ≤ d^2 := calc
    _ ≤ e^2*(4*(t/e)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (log_sq hq1) (sq_nonneg e)
    _ = 4*e*t := by field_simp
    _ ≤ d^3*t := mul_le_mul_of_nonneg_right he3 ht.le
    _ = d^2*(d*t) := by ring
    _ ≤ d^2 := mul_le_of_le_one_right (sq_nonneg d) hprod
  have hlog := (sq_le_sq₀ hl hd.le).mp hsq
  constructor <;> linarith

private lemma nonpos_side {x e t : ℝ} (he : 0 < e) (ht : 0 < t) (hx : 0 ≤ x)
    (eq : t+e*Real.log (t/e) = -(x^3)-e*x) :
    t ≤ e ∧ x^3*t ≤ e^2 ∧ x^6*t ≤ 4*e^3 := by
  have hx3 := pow_nonneg hx 3
  have hex := mul_nonneg he.le hx
  have hte : t ≤ e := by
    by_contra! h
    have hq1 : 1 ≤ t/e := (le_div_iff₀ he).mpr (by linarith)
    linarith [mul_nonneg he.le (Real.log_nonneg hq1)]
  have hq1 : 1 ≤ e/t := (le_div_iff₀ ht).mpr (by linarith)
  have hlog : x^3 ≤ e*Real.log (e/t) := by
    rw [← inv_div, Real.log_inv]
    linarith
  refine ⟨hte, ?_, ?_⟩
  · apply (le_div_iff₀ ht).mp
    calc
      x^3 ≤ e*Real.log (e/t) := hlog
      _ ≤ e*(e/t) := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (div_pos he ht)]) he.le
      _ = e^2/t := by ring
  · apply (le_div_iff₀ ht).mp
    calc
      x^6 = (x^3)^2 := by ring
      _ ≤ (e*Real.log (e/t))^2 := pow_le_pow_left₀ hx3 hlog 2
      _ ≤ e^2*(4*(e/t)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (log_sq hq1) (sq_nonneg e)
      _ = 4*e^3/t := by ring

theorem control {x e t d : ℝ} (he : 0 < e) (ht : 0 < t)
    (hd : 0 < d) (hd1 : d ≤ 1/10000) (hed : e ≤ d) (he3 : 4*e ≤ d^3)
    (hx20 : |x| ≤ 20) (eq : t+e*Real.log (t/e) = x^3+e*x) :
    let a := t / (t+e)
    let c := t*e / (t+e)^3
    |t-(max x 0)^3| ≤ 21*d ∧ |x*a-max x 0| ≤ d ∧ x^4*c ≤ 2*d ∧ e^2*c ≤ e := by
  let a := t/(t+e)
  let b := e/(t+e)
  let c := t*e/(t+e)^3
  change |t-(max x 0)^3| ≤ 21*d ∧ |x*a-max x 0| ≤ d ∧ x^4*c ≤ 2*d ∧ e^2*c ≤ e
  have hp := add_pos ht he
  have ha : 0 ≤ a := (div_pos ht hp).le
  have hb : 0 ≤ b := (div_pos he hp).le
  have hc : 0 ≤ c := (div_pos (mul_pos ht he) (pow_pos hp _)).le
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hec : e*c ≤ a := calc
    _ = a*b^2 := by dsimp [a,b,c]; field_simp
    _ ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hb hb1)
  have htc : t*c ≤ b := calc
    _ = b*a^2 := by dsimp [a,b,c]; field_simp
    _ ≤ b := mul_le_of_le_one_right hb (pow_le_one₀ ha ha1)
  have hec' : e^2*c ≤ e := calc
    _ = e*(e*c) := by ring
    _ ≤ e := mul_le_of_le_one_right he.le (hec.trans ha1)
  have htb : t*b=e*a := by dsimp [a,b]; ring
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    obtain ⟨h₁,h₂⟩ := nonneg_side he ht hd hd1 hed he3 hx (le_of_abs_le hx20) eq
    have hxb : x*b ≤ d := interpolate hx hd hb hb1 (by
      calc
        x^3*b ≤ (2*t)*b := mul_le_mul_of_nonneg_right h₁ hb
        _ = 2*(e*a) := by rw [mul_assoc, htb]
        _ ≤ d^3 := by linarith [mul_le_of_le_one_right he.le ha1])
    refine ⟨h₂, ?_, ?_, hec'⟩
    · rw [show x*a-x = -(x*b) by linear_combination x*hab, abs_neg, abs_of_nonneg (mul_nonneg hx hb)]
      exact hxb
    · calc
        x^4*c = x^3*(x*c) := by ring
        _ ≤ (2*t)*(x*c) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hx hc)
        _ = 2*x*(t*c) := by ring
        _ ≤ 2*x*b := mul_le_mul_of_nonneg_left htc (by positivity)
        _ ≤ 2*d := by linarith
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx']
    let y := -x
    have hy : 0 ≤ y := neg_nonneg.mpr hx'
    have heq : t+e*Real.log (t/e) = -(y^3)-e*y := by rw [eq]; dsimp [y]; ring
    obtain ⟨h₀,h₃,h₆⟩ := nonpos_side he ht hy heq
    have hea : e*a ≤ t := htb.symm.le.trans (mul_le_of_le_one_right ht.le hb1)
    have hy3a : y^3*a ≤ e := by
      apply le_of_mul_le_mul_left _ he
      linarith [mul_le_mul_of_nonneg_left hea (pow_nonneg hy 3)]
    have hy3c : y^3*c ≤ 1 := by
      apply le_of_mul_le_mul_left _ he
      linarith [mul_le_mul_of_nonneg_left hec (pow_nonneg hy 3)]
    have hy6a : y^6*a ≤ 4*e^2 := by
      apply le_of_mul_le_mul_left _ he
      linarith [mul_le_mul_of_nonneg_left hea (pow_nonneg hy 6)]
    have hy6c : y^6*c ≤ 4*e := by
      apply le_of_mul_le_mul_left _ he
      linarith [mul_le_mul_of_nonneg_left hec (pow_nonneg hy 6)]
    refine ⟨?_, ?_, ?_, hec'⟩
    · rw [zero_pow (by decide), sub_zero, abs_of_pos ht]
      linarith
    · rw [sub_zero, abs_mul, abs_of_nonpos hx', abs_of_nonneg ha]
      exact interpolate hy hd ha ha1 (by linarith)
    · have h := interpolate hy hd (mul_nonneg (pow_nonneg hy 3) hc) hy3c
        (show y^3*(y^3*c) ≤ d^3 by linarith)
      rw [show x^4*c = y*(y^3*c) by dsimp [y]; ring]
      linarith

end
end Cap75.Wall
