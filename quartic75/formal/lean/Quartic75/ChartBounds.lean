import Quartic75.Main

/-!
# Location of the exterior brackets for the fixed data

The tangency level T is a supremum. Its value at x = 0 already
gives a sufficient lower bound. Estimating the logarithm of the
ratio Q/A avoids separate numerical enclosures of the two logarithms.
-/

namespace Quartic75.Chart
open Set
noncomputable section

theorem m_bounds : 735 < m ∧ m < 736 := by
  unfold m
  exact_mod_cast And.intro Data.parameters.2.2.2.2.2.1 Data.parameters.2.2.2.2.2.2.1

theorem m_pos : 0 < m := by linarith only [m_bounds.1]

private theorem real_bounds {x y z : ℚ} (h : x < y ∧ y < z) :
    (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < (z : ℝ) := ⟨Rat.cast_lt.mpr h.1, Rat.cast_lt.mpr h.2⟩

theorem p_bounds : (101/100 : ℝ) < Data.p ∧ (Data.p : ℝ) < 11/10 := by
  have h : (101/100 : ℚ) < Data.p ∧ Data.p < 11/10 := by
    constructor <;> linarith only [Data.p_bounds.1,Data.p_bounds.2]
  have hr := real_bounds h
  push_cast at hr
  exact hr

theorem q_bounds : (125/10 : ℝ) < Data.q ∧ (Data.q : ℝ) < 1254/100 := by
  have h : (125/10 : ℚ) < Data.q ∧ Data.q < 1254/100 := by
    constructor <;> linarith only [Data.q_bounds.1,Data.q_bounds.2]
  have hr := real_bounds h
  push_cast at hr
  exact hr

theorem d_bounds : (25/100 : ℝ) < Data.d ∧ (Data.d : ℝ) < 258/1000 := by
  have h : (25/100 : ℚ) < Data.d ∧ Data.d < 258/1000 := by
    constructor <;> linarith only [Data.d_bounds.1,Data.d_bounds.2]
  have hr := real_bounds h
  push_cast at hr
  exact hr

theorem unit_rotation : (Data.c : ℝ)^2 + (Data.e : ℝ)^2 = 1 := by
  exact_mod_cast Data.unit_rotation

theorem Q_formula (x y : ℝ) : Q x y = 1 - x^2 - y^2 := by
  unfold Q Aux.Q Aux.U Aux.W
  linear_combination -(x^2+y^2) * unit_rotation

theorem K_upper (x y : ℝ) : K x y ≤ 1 := by
  have hp : (0 : ℝ) ≤ Data.p := by linarith only [p_bounds.1]
  have hq : (0 : ℝ) ≤ Data.q := by linarith only [q_bounds.1]
  unfold K Aux.K
  linarith only [mul_nonneg hp (sq_nonneg (Aux.U x y)),
    mul_nonneg hq (sq_nonneg (Aux.W x y))]

theorem wall_at_zero :
    933/1000 < Q 0 (-Data.d) ∧ 1/10 < K 0 (-Data.d) := by
  have hu : 933/1000 < Q 0 (-Data.d) := by
    rw [Q_formula]
    nlinarith only [d_bounds.1,d_bounds.2]
  refine ⟨hu,?_⟩
  have hp : (Data.p : ℝ) ≤ 13 := by linarith only [p_bounds.2]
  have hq : (Data.q : ℝ) ≤ 13 := by linarith only [q_bounds.2]
  unfold Q Aux.Q at hu
  unfold K Aux.K
  linarith only [hu, mul_le_mul_of_nonneg_right hp (sq_nonneg (Aux.U 0 (-Data.d))),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (Aux.W 0 (-Data.d)))]

/-- Value of the unperturbed wall level at zero. -/
theorem T_lower :
    Real.log (Q 0 (-Data.d)) + Real.log (K 0 (-Data.d)) / m ≤ T := by
  unfold T
  apply le_csSup
  · refine ⟨0,?_⟩
    rintro _ ⟨x,hq,hk,rfl⟩
    have hu : Q x (-Data.d) ≤ 1 := by
      rw [Q_formula]
      nlinarith only [sq_nonneg x, sq_nonneg (Data.d : ℝ)]
    exact add_nonpos (Real.log_nonpos hq.le hu)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hk.le (K_upper _ _)) m_pos.le)
  · exact ⟨0, by linarith only [wall_at_zero.1], by linarith only [wall_at_zero.2], rfl⟩

def A : ℝ := 1 - 1 / (Data.q : ℝ)

theorem A_bounds : 92/100 < A ∧ A < 9205/10000 := by
  have hp : (0 : ℝ) < Data.q := by linarith only [q_bounds.1]
  have hl : (795/10000 : ℝ) < 1 / (Data.q : ℝ) :=
    (lt_div_iff₀ hp).2 (by linarith only [q_bounds.2])
  have hu : 1 / (Data.q : ℝ) < 8/100 :=
    (div_lt_iff₀ hp).2 (by linarith only [q_bounds.1])
  unfold A
  constructor <;> linarith only [hl,hu]

theorem late_start : m * Real.log (72/100) + C ≤ -85 := by
  have ha : 0 < A := by linarith only [A_bounds.1]
  have hq : (0 : ℝ) < Data.q := by linarith only [q_bounds.1]
  have hr : Real.log (72/100) - Real.log A < -21/100 := by
    rw [← Real.log_div (by norm_num) ha.ne']
    have hv : 72/100 / A < 79/100 := (div_lt_iff₀ ha).2 (by linarith only [A_bounds.1])
    have hl := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 72/100) ha)
    linarith only [hl,hv]
  have hC : Real.log (m / (Data.q : ℝ)) < 59 := by
    have hv : m / (Data.q : ℝ) < 60 :=
      (div_lt_iff₀ hq).2 (by linarith only [m_bounds.2,q_bounds.1])
    have hl := Real.log_le_sub_one_of_pos (div_pos m_pos hq)
    linarith only [hl,hv]
  have hA : -(1/10) < Real.log A := by
    have hv : 1/A < 11/10 := (div_lt_iff₀ ha).2 (by linarith only [A_bounds.1])
    rw [one_div] at hv
    linarith only [hv,Real.one_sub_inv_le_log_of_pos ha]
  change m * Real.log (72/100) + (Real.log (m / (Data.q : ℝ)) - (m+1)*Real.log A) ≤ -85
  linarith only [mul_lt_mul_of_pos_left hr m_pos, hC,hA,m_bounds.1]

theorem chord_start : 3 < m * Chord.energy T (95/1000) + C := by
  let u := Q 0 (-Data.d)
  let k := K 0 (-Data.d)
  have hu : 933/1000 < u := wall_at_zero.1
  have hk : 1/10 < k := wall_at_zero.2
  have hu' : 0 < u := by linarith only [hu]
  have hk' : 0 < k := by linarith only [hk]
  have ha : 0 < A := by linarith only [A_bounds.1]
  have hq : (0 : ℝ) < Data.q := by linarith only [q_bounds.1]
  have hr : 133/10000 < Real.log u - Real.log A := by
    rw [← Real.log_div hu'.ne' ha.ne']
    have hv : A/u < 9867/10000 := (div_lt_iff₀ hu').2 (by linarith only [A_bounds.2,hu])
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hu' ha)
    rw [inv_div] at hl
    linarith only [hl,hv]
  have hC : 0 ≤ Real.log k + Real.log (m / (Data.q : ℝ)) := by
    rw [← Real.log_mul hk'.ne' (div_pos m_pos hq).ne']
    apply Real.log_nonneg
    rw [← mul_div_assoc, le_div_iff₀ hq]
    linarith only [mul_lt_mul_of_pos_right hk m_pos, m_bounds.1,q_bounds.2]
  have hA : Real.log A ≤ 0 := Real.log_nonpos ha.le (by linarith only [A_bounds.2])
  have ht : m * Real.log u + Real.log k ≤ m * T := by
    have hv := mul_le_mul_of_nonneg_left T_lower m_pos.le
    rw [mul_add, mul_div_cancel₀ _ m_pos.ne'] at hv
    exact hv
  change 3 < m * (T - (95/1000)^2) + (Real.log (m / (Data.q : ℝ)) - (m+1)*Real.log A)
  linarith only [mul_lt_mul_of_pos_left hr m_pos, ht,hC,hA,m_bounds.1]

theorem chord_scale : 0 < Cheb.ordinary ∧ Cheb.ordinary < 3/10^22 := by
  constructor <;> linarith only [Cheb.ordinary_bounds.1,Cheb.ordinary_bounds.2]

theorem tolerance_lt {n : ℕ} (hn : n < 50000) : Cheb.tolerance < 1/10^n := by
  have h : Data.tol < (1/10 : ℚ)^n :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hn
  have hr : (Data.tol : ℝ) < ((1/10 : ℚ)^n : ℚ) := Rat.cast_lt.mpr h
  push_cast at hr
  rw [one_div_pow] at hr
  exact hr

theorem late_small : Cheb.tolerance < Exterior.Late.valueMargin :=
  tolerance_lt (n := 32) (by decide)

theorem chord_small : Cheb.tolerance < 1/10^394 :=
  tolerance_lt (n := 394) (by decide)

/-! ## Wall geometry for the central and exterior contours -/

theorem rotation_bounds :
    (93/100 : ℝ) < Data.c ∧ (Data.c : ℝ) < 94/100 ∧
    (36/100 : ℝ) < Data.e ∧ (Data.e : ℝ) < 37/100 := by
  have hl : (188/1000 : ℚ) < Data.t := by linarith only [Data.t_bounds.1]
  have hu : Data.t < 19/100 := by linarith only [Data.t_bounds.2]
  have hp : 0 < 1 + Data.t^2 := by positivity
  have hc : 93/100 < Data.c ∧ Data.c < 94/100 := by
    unfold Data.c
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith only [hl,hu]
  have he : 36/100 < Data.e ∧ Data.e < 37/100 := by
    unfold Data.e
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith only [hl,hu]
  have hc' := real_bounds hc
  have he' := real_bounds he
  push_cast at hc' he'
  exact ⟨hc'.1,hc'.2,he'⟩

theorem axis_clearance :
    1/1000 < (Data.c : ℝ) / Real.sqrt Data.q - Data.d := by
  have hq : (0 : ℝ) < Data.q := by linarith only [q_bounds.1]
  have hr := Real.sqrt_pos.mpr hq
  have hu : Real.sqrt Data.q < 355/100 :=
    by nlinarith only [Real.sq_sqrt hq.le, q_bounds.2]
  have h : 26/100 < (Data.c : ℝ) / Real.sqrt Data.q :=
    (lt_div_iff₀ hr).2 (by linarith only [hu,rotation_bounds.1])
  linarith only [h,d_bounds.2]

theorem K_formula (x y : ℝ) : K x y =
    1 - Data.p * (x^2+y^2) - ((Data.q : ℝ) - Data.p) * (Aux.W x y)^2 := by
  have h := Q_formula x y
  unfold Q Aux.Q at h
  unfold K Aux.K
  linear_combination (Data.p : ℝ) * h

private theorem cd_bounds :
    (23/100 : ℝ) < (Data.c : ℝ) * Data.d ∧ (Data.c : ℝ) * Data.d < 243/1000 := by
  obtain ⟨hl,hu,_⟩ := rotation_bounds
  constructor <;> nlinarith only [hl,hu,d_bounds.1,d_bounds.2]

private theorem wall_reference :
    1/100 < Aux.W (3/4) (-Data.d) ∧ 0 < K (3/4) (-Data.d) := by
  have hl : 1/100 < Aux.W (3/4) (-Data.d) := by
    unfold Aux.W
    linarith only [rotation_bounds.2.2.1,cd_bounds.2]
  have hu : Aux.W (3/4) (-Data.d) < 5/100 := by
    unfold Aux.W
    linarith only [rotation_bounds.2.2.2,cd_bounds.1]
  refine ⟨hl,?_⟩
  have hb : ((3/4 : ℝ)^2 + (-Data.d : ℝ)^2) ≤ 64/100 := by
    nlinarith only [d_bounds.1,d_bounds.2]
  have hw : Aux.W (3/4) (-Data.d)^2 ≤ (5/100)^2 := by nlinarith only [hl,hu]
  have hr : (Data.q : ℝ) - Data.p ≤ 12 := by linarith only [q_bounds.2,p_bounds.1]
  rw [K_formula]
  have hU := mul_le_mul p_bounds.2.le hb (by positivity) (by norm_num)
  have hW := mul_le_mul hr hw (by positivity) (by norm_num)
  linarith only [hU,hW]

theorem wall_left {x : ℝ} (hx : x < 0) : Aux.W x (-Data.d) < -1/100 := by
  have he : (0 : ℝ) < Data.e := by linarith only [rotation_bounds.2.2.1]
  unfold Aux.W
  linarith only [mul_neg_of_pos_of_neg he hx, cd_bounds.1]

theorem wall_right {x : ℝ} (hx : 0 < x) (hk : K x (-Data.d) = 0) :
    1/100 < Aux.W x (-Data.d) := by
  have hp : (0 : ℝ) < Data.p := by linarith only [p_bounds.1]
  have hq : (0 : ℝ) < Data.q := by linarith only [q_bounds.1]
  have hs : (3/4 : ℝ) < x := by
    by_contra! he
    have ht : 0 ≤ 3/4 - x := sub_nonneg.mpr he
    have hz : 0 < K 0 (-Data.d) := by linarith only [wall_at_zero.2]
    have hr : 0 < K (3/4) (-Data.d) := wall_reference.2
    have id : (3/4) * K x (-Data.d) =
        (3/4 - x) * K 0 (-Data.d) + x * K (3/4) (-Data.d) +
        (3/4)*x*(3/4 - x)*((Data.p : ℝ)*(Data.c : ℝ)^2 + (Data.q : ℝ)*(Data.e : ℝ)^2) := by
      unfold K Aux.K Aux.U Aux.W
      ring
    rw [hk,mul_zero] at id
    have hi : 0 < (3/4 - x) * K 0 (-Data.d) + x * K (3/4) (-Data.d) +
        (3/4)*x*(3/4 - x)*((Data.p : ℝ)*(Data.c : ℝ)^2 + (Data.q : ℝ)*(Data.e : ℝ)^2) :=
      by positivity
    exact hi.ne id
  have he : (0 : ℝ) < Data.e := by linarith only [rotation_bounds.2.2.1]
  apply wall_reference.1.trans
  unfold Aux.W
  linarith only [mul_lt_mul_of_pos_left hs he]

/-- The absolute height on the major-axis saddle has factors
Q = m(1 - 1/p)/(m+1) and |K| = (p - 1)/(m+1). -/
def saddle : ℝ :=
  Real.log (m / (m+1) * (1-1/(Data.p : ℝ))) + Real.log (((Data.p : ℝ)-1)/(m+1)) / m

def wallMax (right : Bool) : ℝ :=
  sSup {s | ∃ x, (if right then 0 < x else x < 0) ∧
    0 < Q x (-Data.d) ∧ K x (-Data.d) < 0 ∧
    s = Real.log (Q x (-Data.d)) + Real.log (-K x (-Data.d)) / m}

/-- At either point x = ±.94, the two positive factors each exceed
their value at the saddle. -/
private theorem outer_reference (x : ℝ) (hx : x = 94/100 ∨ x = -(94/100)) :
    3/100 < Q x (-Data.d) ∧ 3/100 < -K x (-Data.d) := by
  have hh : x^2 = (94/100)^2 := by rcases hx with rfl | rfl <;> ring
  have he := rotation_bounds.2.2.1
  have hw : (95/1000)^2 ≤ Aux.W x (-Data.d)^2 := by
    rcases hx with h | h
    · have hl : 95/1000 ≤ Aux.W x (-Data.d) := by
        unfold Aux.W
        rw [h]
        linarith only [he,cd_bounds.2]
      nlinarith only [hl]
    · have hu : Aux.W x (-Data.d) ≤ -(95/1000) := by
        unfold Aux.W
        rw [h]
        linarith only [he,cd_bounds.1]
      nlinarith only [hu]
  have hlow : (94/100 : ℝ) ≤ x^2 + (-Data.d : ℝ)^2 := by
    nlinarith only [hh,d_bounds.1]
  constructor
  · rw [Q_formula]
    nlinarith only [hh,d_bounds.1,d_bounds.2]
  · rw [K_formula]
    have hr : 11 ≤ (Data.q : ℝ) - Data.p := by linarith only [q_bounds.1,p_bounds.2]
    have hU := mul_le_mul p_bounds.1.le hlow (by norm_num) (by linarith only [p_bounds.1])
    have hW := mul_le_mul hr hw (by norm_num) (by linarith only [hr])
    linarith only [hU,hW]

theorem saddle_below_wall (right : Bool) : saddle < wallMax right := by
  have hp : (1 : ℝ) < Data.p := by linarith only [p_bounds.1]
  have hp' : (Data.p : ℝ) < 103/100 := by
    have h : Data.p < 103/100 := by linarith only [Data.p_bounds.2]
    have h' : (Data.p : ℝ) < ((103/100 : ℚ) : ℝ) := Rat.cast_lt.mpr h
    push_cast at h'
    exact h'
  have hp0 : (0 : ℝ) < Data.p := lt_trans zero_lt_one hp
  have hm : 0 < m+1 := by linarith only [m_pos]
  have hv : 0 < 1-1/(Data.p : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hp0).2 (by linarith only [hp]))
  have hv' : 97/100 < 1/(Data.p : ℝ) :=
    (lt_div_iff₀ hp0).2 (by linarith only [hp'])
  have hu : m/(m+1) < 1 := (div_lt_iff₀ hm).2 (by linarith)
  have hQ : m/(m+1) * (1-1/(Data.p : ℝ)) < 3/100 := by
    linarith only [mul_lt_mul_of_pos_right hu hv,hv']
  have hK : ((Data.p : ℝ)-1)/(m+1) < 3/100 :=
    (div_lt_iff₀ hm).2 (by linarith only [hp',m_pos])
  let x : ℝ := if right then 94/100 else -(94/100)
  obtain ⟨hx,hk⟩ := outer_reference x (by unfold x; split <;> simp)
  have hQ' := Real.log_lt_log (mul_pos (div_pos m_pos hm) hv) (hQ.trans hx)
  have hK' := Real.log_lt_log (div_pos (sub_pos.mpr hp) hm) (hK.trans hk)
  unfold saddle wallMax
  apply lt_of_lt_of_le (add_lt_add hQ' (div_lt_div_of_pos_right hK' m_pos))
  apply le_csSup
  · refine ⟨Real.log 13 / m,?_⟩
    rintro _ ⟨z,_,hQz,hKz,rfl⟩
    have hqu : Q z (-Data.d) ≤ 1 := by
      rw [Q_formula]
      nlinarith only [sq_nonneg z,sq_nonneg (Data.d : ℝ)]
    have hku : -K z (-Data.d) ≤ 13 := by
      unfold K Aux.K
      unfold Q Aux.Q at hQz
      have hu : (Data.p : ℝ) ≤ 13 := by linarith only [hp']
      have hw : (Data.q : ℝ) ≤ 13 := by linarith only [q_bounds.2]
      linarith only [hQz, mul_le_mul_of_nonneg_right hu (sq_nonneg (Aux.U z (-Data.d))),
        mul_le_mul_of_nonneg_right hw (sq_nonneg (Aux.W z (-Data.d)))]
    have h1 := Real.log_nonpos hQz.le hqu
    have h2 := div_le_div_of_nonneg_right (Real.log_le_log (neg_pos.mpr hKz) hku) m_pos.le
    linarith only [h1,h2]
  · refine ⟨x,?_,by linarith only [hx],by linarith only [hk],rfl⟩
    unfold x
    cases right <;> norm_num

end
end Quartic75.Chart
