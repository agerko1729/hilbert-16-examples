import Quartic77.Concrete
import Quartic77.Degree
import Quartic77.Projective

/-!
# Degree, rotation and sizes of the specified integer-exponent quartic

Only the short defining expressions for the geometry and inputs need
numerical evaluation. Bounds for epsilon and the calibrated constant
avoid expanding their rational expressions.
-/

namespace Quartic77.Concrete

set_option exponentiation.threshold 512

theorem eps_pos : 0 < Input.eps := by
  unfold Input.eps Input.Huge
  positivity

theorem eps_eq : Input.eps = (1/10 : ℚ)^125000000 := by
  unfold Input.eps Input.Huge
  rw [one_div_pow, ← pow_mul]

theorem eps_small : Input.eps < (1/10 : ℚ)^30 := by
  rw [eps_eq]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)

theorem rotation_positive : 0 < raw.c ∧ raw.c < 1 ∧ 0 < raw.e ∧ raw.e < 1 := by
  have h : 0 < Input.w0 ∧ Input.w0 < 1 := by norm_num [Input.w0, Input.scale]
  have hc : 0 < raw.c := by
    change 0 < (1-Input.w0^2)/(1+Input.w0^2)
    exact div_pos (by nlinarith [h.1, h.2]) (by positivity)
  have he : 0 < raw.e := by
    change 0 < 2*Input.w0/(1+Input.w0^2)
    exact div_pos (by linarith only [h.1]) (by positivity)
  exact ⟨hc, by nlinarith only [hc, he, raw.unit_rotation], he,
    by nlinarith only [hc, he, raw.unit_rotation]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem det_pos : 0 < det := by
  norm_num [det, U, W, bP, bQ, Q, V, c, e, Params.c, Params.e, Input.approx,
    Input.w0, Input.d, Input.xm, Input.xi, Input.scale]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem p_bounds : 10132/10000 ≤ p ∧ p ≤ 10133/10000 := by
  norm_num [p, det, U, W, bP, bQ, Q, V, c, e, Params.c, Params.e, Input.approx,
    Input.w0, Input.d, Input.xm, Input.xi, Input.scale]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem q_bounds : 104915/10000 ≤ q ∧ q ≤ 104916/10000 := by
  norm_num [q, det, U, W, bP, bQ, Q, V, c, e, Params.c, Params.e, Input.approx,
    Input.w0, Input.d, Input.xm, Input.xi, Input.scale]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem p_near : |p - Input.p| < 1/10^400 := by
  norm_num [p, det, U, W, bP, bQ, Q, V, c, e, Params.c, Params.e, Input.approx,
    Input.p, Input.w0, Input.d, Input.xm, Input.xi, Input.scale]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem q_near : |q - Input.q| < 1/10^400 := by
  norm_num [q, det, U, W, bP, bQ, Q, V, c, e, Params.c, Params.e, Input.approx,
    Input.q, Input.w0, Input.d, Input.xm, Input.xi, Input.scale]

theorem d_bounds : 28/100 < Input.d ∧ Input.d < 29/100 := by
  norm_num [Input.d, Input.scale]

theorem gamma_bounds : 1/2 < Input.gamma ∧ Input.gamma < 1 := by
  norm_num [Input.gamma, Input.scale]

theorem t0_bounds : -1 < t0 ∧ t0 < 0 := by
  have h : -1 < Input.t0 - tolerance ∧ Input.t0+tolerance < 0 := by
    norm_num [Input.t0, Input.scale, tolerance]
  exact ⟨h.1.trans_le t0_lower, t0_upper.trans_lt h.2⟩

theorem controlBounds : ControlBounds normalized := by
  constructor
  · rfl
  · change 1 < p
    linarith only [p_bounds.1]
  · exact q_bounds.1
  · exact q_bounds.2
  · change 2/5 ≤ Input.a0
    norm_num [Input.a0,Input.scale]
  · change 0 ≤ Input.a1
    norm_num [Input.a1,Input.scale]
  · change Input.a1 ≤ 5
    norm_num [Input.a1,Input.scale]
  · rfl
  · change Input.a3 ≤ 113227642/10^10
    norm_num [Input.a3,Input.scale]
  · change -1/10 ≤ Input.a4
    norm_num [Input.a4,Input.scale]
  · change Input.a4 ≤ -249592186/10^10
    norm_num [Input.a4,Input.scale]
  · change 0 ≤ Input.a5
    norm_num [Input.a5,Input.scale]
  · change Input.a5 ≤ 137520653/10^10
    norm_num [Input.a5,Input.scale]
  · change |Input.y1| ≤ 1
    norm_num [Input.y1,Input.scale]
  · change |Input.y2| ≤ 3
    norm_num [Input.y2,Input.scale]
  · change |Input.y3| ≤ 1
    norm_num [Input.y3,Input.scale]
  · change |Input.y4| ≤ 4
    norm_num [Input.y4,Input.scale]
  · change |Input.y5| ≤ 1/5
    norm_num [Input.y5,Input.scale]
  · change |Input.y6| ≤ 2/10^7
    norm_num [Input.y6,Input.scale]

theorem degreeBounds : DegreeBounds raw := by
  apply DegreeBounds.toRaw
  constructor
  · exact controlBounds.p_lower
  · change p ≤ q
    linarith only [p_bounds.2, q_bounds.1]
  · change (0:ℚ) < 2789
    norm_num
  · exact eps_pos
  · change 0 < Input.gamma
    linarith only [gamma_bounds.1]
  · exact gamma_bounds.2.le
  · change 0 < Input.d
    linarith only [d_bounds.1]
  · change Input.d ≤ 1/2
    linarith only [d_bounds.2]
  · rw [controlBounds.a2_eq]
    norm_num
  · rw [abs_of_nonneg controlBounds.a5_lower]
    linarith only [controlBounds.a5_upper]
  · change Input.t5 < 0
    norm_num [Input.t5, Input.scale]

theorem pressure_bounds :
    |raw.a0| ≤ 6 ∧ |raw.a1| ≤ 6 ∧ |raw.a2| ≤ 6 ∧ |raw.a3| ≤ 6 ∧
    |raw.a4| ≤ 6 ∧ |raw.a5| ≤ 6 ∧ |raw.g| ≤ 6 ∧
    |raw.t0| ≤ 6 ∧ |raw.t1| ≤ 6 ∧ |raw.t3| ≤ 6 ∧ |raw.t5| ≤ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change |Input.a0| ≤ 6
    norm_num [Input.a0,Input.scale]
  · change |Input.a1| ≤ 6
    norm_num [Input.a1,Input.scale]
  · change |Input.a2| ≤ 6
    norm_num [Input.a2]
  · change |Input.a3| ≤ 6
    norm_num [Input.a3,Input.scale]
  · change |Input.a4| ≤ 6
    norm_num [Input.a4,Input.scale]
  · change |Input.a5| ≤ 6
    norm_num [Input.a5,Input.scale]
  · change |Input.g| ≤ 6
    norm_num [Input.g,Input.scale]
  · change |t0| ≤ 6
    rw [abs_of_neg t0_bounds.2]
    linarith only [t0_bounds.1]
  · change |Input.t1| ≤ 6
    norm_num [Input.t1,Input.scale]
  · change |Input.t3| ≤ 6
    norm_num [Input.t3,Input.scale]
  · change |Input.t5| ≤ 6
    norm_num [Input.t5,Input.scale]

theorem raw_sizes :
    |raw.y1| ≤ 1 ∧ |raw.y2| ≤ 9 ∧ |raw.y3| ≤ 3 ∧
      |raw.y4| ≤ 5 ∧ |raw.y5| ≤ 1 ∧ |raw.y6| ≤ 50 :=
  controlBounds.raw_sizes

/-- Both components of the specified field have exact polynomial degree four. -/
theorem degrees : (polyX raw).totalDegree = 4 ∧ (polyZ raw).totalDegree = 4 :=
  Quartic77.degrees raw degreeBounds

theorem system_lipschitz : LocallyLipschitz system := field_lipschitz raw

theorem system_projective (X Z : ℝ) (hz : Z ≠ 0) :
    let x := X/Z
    let y := 1/Z-(raw.d:ℝ)
    system (X,Z) =
      (Z^4*(-x*Aux.alphaX raw x y - Aux.L raw y*Aux.alphaY raw x y),
        Z^4*(-Aux.alphaX raw x y)) :=
  field_projective raw X Z hz

/-- Restriction of the unshifted inner conic to the cutting line. -/
def K (x : ℚ) := 1 - p*(U x)^2 - q*(W x)^2

theorem unit_rotation : c^2 + e^2 = 1 := Input.approx.unit_rotation

theorem wallQ (x : ℚ) : Q x = 1-(U x)^2-(W x)^2 := by
  unfold Q V U W
  linear_combination (x^2 + Input.d^2) * unit_rotation

private theorem linear_system {u w b a l : ℚ} (hn : u*a-w*b ≠ 0) :
    ((a-w*l)/(u*a-w*b))*u + ((u*l-b)/(u*a-w*b))*w = 1 ∧
    ((a-w*l)/(u*a-w*b))*b + ((u*l-b)/(u*a-w*b))*a = l := by
  have h : a*u - w*b ≠ 0 := by rw [mul_comm a u]; exact hn
  constructor <;> field_simp <;> ring

theorem cramer :
    p*(U Input.xm)^2 + q*(W Input.xm)^2 = 1 ∧
    p*bP + q*bQ = 2789*Input.xi :=
  linear_system det_pos.ne'

theorem K_xm : K Input.xm = 0 := by
  unfold K
  linarith only [cramer.1]

/-- The cut derivative of Q^2789 K vanishes at the rational abscissa xi. -/
theorem tangency :
    2789*Input.xi*K Input.xi + Q Input.xi*(p*c*U Input.xi + q*e*W Input.xi) = 0 := by
  have h := cramer.2
  unfold bP bQ at h
  unfold K
  linear_combination -h

theorem weight_pos : 0 < p*c^2+q*e^2 := by
  have hc : 0 < c := rotation_positive.1
  have hp : 0 < p := by linarith only [p_bounds.1]
  have hq : 0 < q := by linarith only [q_bounds.1]
  positivity

theorem xp_plus :
    (p*c^2+q*e^2)*(xp+Input.xm) = 2*c*e*Input.d*(q-p) := by
  rw [xp, sub_add_cancel, mul_div_cancel₀ _ weight_pos.ne']

theorem K_factor (x : ℚ) : K x = (p*c^2+q*e^2)*(x-Input.xm)*(xp-x) := by
  have h := K_xm
  unfold K U W at h ⊢
  linear_combination h - (x-Input.xm)*xp_plus

theorem K_xp : K xp = 0 := by rw [K_factor]; ring

theorem cut_order : Input.xm < 0 ∧ 0 < Input.xi ∧ Input.xi < -Input.xm ∧ -Input.xm < xp := by
  have hc : 0 < c := rotation_positive.1
  have he : 0 < e := rotation_positive.2.2.1
  have hd : 0 < Input.d := by linarith only [d_bounds.1]
  have hpq : 0 < q-p := by linarith only [p_bounds.2,q_bounds.1]
  have hh : 0 < 2*c*e*Input.d*(q-p)/(p*c^2+q*e^2) :=
    div_pos (by positivity) weight_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Input.xm, Input.scale]
  · norm_num [Input.xi, Input.scale]
  · norm_num [Input.xi, Input.xm, Input.scale]
  · unfold xp
    linarith only [hh]

theorem K_xi_pos : 0 < K Input.xi := by
  rw [K_factor]
  obtain ⟨hm, hi, hij, hjp⟩ := cut_order
  exact mul_pos (mul_pos weight_pos (by linarith)) (by linarith)

theorem Q_xi_pos : 0 < Q Input.xi := by
  norm_num [Q, V, Input.d, Input.xi, Input.scale]

theorem U_xm_neg : U Input.xm < 0 := by
  norm_num [U, c, e, Params.c, Params.e, Input.approx, Input.w0, Input.d, Input.xm, Input.scale]

theorem cut_heights : 0 < Q xp ∧ Q xp < Q Input.xm ∧ Q Input.xm < A := by
  have hp : 1 < p := by linarith only [p_bounds.1]
  have hpq : p < q := by linarith only [p_bounds.2, q_bounds.1]
  have hq : 0 < q := lt_trans zero_lt_one (hp.trans hpq)
  refine ⟨?_, ?_, ?_⟩
  · have h := K_xp
    unfold K at h
    have h' := mul_nonneg (sub_nonneg.mpr hpq.le) (sq_nonneg (W xp))
    have he : 0 < p*(1 - (U xp)^2 - (W xp)^2) := by linarith only [hp,h,h']
    rw [wallQ]
    exact pos_of_mul_pos_right he (lt_trans zero_lt_one hp).le
  · obtain ⟨hm,_,_,hx⟩ := cut_order
    unfold Q
    nlinarith only [hm,hx]
  · rw [wallQ, A]
    have hu : 0 < (q-p)*(U Input.xm)^2 :=
      mul_pos (sub_pos.mpr hpq) (sq_pos_of_neg U_xm_neg)
    have he : 1/q < (U Input.xm)^2 + (W Input.xm)^2 := by
      rw [div_lt_iff₀ hq]
      linarith only [cramer.1, hu]
    linarith only [he]

theorem r_order : 0 < r xp ∧ r xp < r Input.xm ∧ r Input.xm < 1 := by
  obtain ⟨ha,hb,hc⟩ := cut_heights
  have hA : 0 < A := (ha.trans hb).trans hc
  exact ⟨div_pos ha hA, (div_lt_div_iff_of_pos_right hA).mpr hb, (div_lt_one hA).mpr hc⟩

theorem coeff_neg : coeff < 0 := by
  have h : (r xp)^2788 < (r Input.xm)^2788 :=
    pow_lt_pow_left₀ r_order.2.1 r_order.1.le (by decide)
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (by norm_num)

end Quartic77.Concrete
