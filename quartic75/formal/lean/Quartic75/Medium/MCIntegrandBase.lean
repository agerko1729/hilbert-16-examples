import Quartic75.Medium.MCData

/-! # Positivity of both medium-chord radicals on the whole rectangle -/
namespace MidChord
open Quartic75 Dyadic Set Function
noncomputable section
set_option autoImplicit false

variable {x b : ℝ}

theorem Q_range (hx : x ∈ domain) : 933/1000 ≤ Q x ∧ Q x ≤ 15/16 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [hx.1,hx.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem wallU_range (hx : x ∈ domain) :
    9/100 ≤ ChordForm.wallU x ∧ ChordForm.wallU x ≤ 11/100 := by
  obtain ⟨c,c',e,e'⟩ := Chart.rotation_bounds
  obtain ⟨d,d'⟩ := Chart.d_bounds
  have x₀ : 0 ≤ x := by linarith only [hx.1]
  have h₁ := mul_nonneg (le_trans (by norm_num) c.le) x₀
  have h₂ := mul_le_mul c'.le hx.2.le x₀ (by norm_num)
  have h₃ := mul_le_mul e.le d.le (by norm_num) (by linarith)
  have h₄ := mul_le_mul e'.le d'.le (by linarith) (by norm_num)
  unfold ChordForm.wallU Aux.U
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem delta_range : 114/10 ≤ ChordForm.delta ∧ ChordForm.delta ≤ 12 := by
  unfold ChordForm.delta
  constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2,Chart.q_bounds.1,Chart.q_bounds.2]

private theorem qr_range (hx : x ∈ domain) :
    78/100 ≤ (Data.q:ℝ)*(1-Q x) ∧ (Data.q:ℝ)*(1-Q x) ≤ 841/1000 := by
  obtain ⟨h₁,h₂⟩ := Q_range hx
  have h₃ := mul_le_mul Chart.q_bounds.1.le
    (show 1/16 ≤ 1-Q x by linarith) (by norm_num) (by linarith only [Chart.q_bounds.1])
  have h₄ := mul_le_mul Chart.q_bounds.2.le (show 1-Q x ≤ 67/1000 by linarith)
    (by linarith) (by norm_num)
  constructor <;> linarith only [h₃,h₄]

theorem K_range (hx : x ∈ domain) : 1/4 ≤ K x ∧ K x ≤ 4/10 := by
  have hK : K x = 1-(Data.q:ℝ)*(1-Q x) + ChordForm.delta*(ChordForm.wallU x)^2 := by
    unfold K Q Contact.K Contact.Q Chart.K Chart.Q ChordForm.delta ChordForm.wallU Aux.K Aux.Q
    ring
  obtain ⟨hu,hu'⟩ := wallU_range hx
  have h₁ := mul_le_mul delta_range.1 (pow_le_pow_left₀ (by norm_num) hu 2)
    (by positivity) ChordForm.delta_pos.le
  have h₂ := mul_le_mul delta_range.2 (pow_le_pow_left₀ (by linarith) hu' 2)
    (sq_nonneg _) (by norm_num)
  obtain ⟨h₃,h₄⟩ := qr_range hx
  constructor <;> linarith only [hK,h₁,h₂,h₃,h₄]

theorem Q_bounds (hx : x ∈ domain) : 1/10 ≤ Q x ∧ Q x ≤ 1 := by
  obtain ⟨h,h'⟩ := Q_range hx
  constructor <;> linarith

theorem K_bounds (hx : x ∈ domain) : 1/10 ≤ K x ∧ K x ≤ 1 := by
  obtain ⟨h,h'⟩ := K_range hx
  constructor <;> linarith

theorem Q_pos (hx : x ∈ domain) : 0 < Q x := lt_of_lt_of_le (by norm_num) (Q_bounds hx).1
theorem K_pos (hx : x ∈ domain) : 0 < K x := lt_of_lt_of_le (by norm_num) (K_bounds hx).1

private theorem log_Q (hx : x ∈ domain) (hb : b ∈ domain) :
    Chart.m * (Real.log (Q x) - Real.log (Q b)) ≤ 1/20 := by
  have hd : Q x - Q b ≤ 5/100000 := by
    simp only [Q,Contact.Q,Chart.Q_formula]
    nlinarith only [hb.1,hb.2,sq_nonneg x]
  have h := Real.log_le_sub_one_of_pos (div_pos (Q_pos hx) (Q_pos hb))
  rw [Real.log_div (Q_pos hx).ne' (Q_pos hb).ne'] at h
  have hh : Q x / Q b ≤ 1 + 6/100000 :=
    (div_le_iff₀ (Q_pos hb)).2 (by linarith only [hd,(Q_range hb).1])
  have hh' : Real.log (Q x) - Real.log (Q b) ≤ 6/100000 := by linarith only [h,hh]
  linarith only [mul_le_mul_of_nonneg_left hh' Chart.m_pos.le,Chart.m_bounds.2]

theorem k_formula (hb : b ∈ right) (x : ℝ) :
    k x b = K b * Real.exp (Chart.m * (Real.log (Q b) - Real.log (Q x))) := by
  unfold k
  have h : Chart.m * (f b - Real.log (Q x)) =
      Real.log (K b) + Chart.m * (Real.log (Q b) - Real.log (Q x)) := by
    change Chart.m * (Real.log (Q b) + Real.log (K b)/Chart.m - Real.log (Q x)) = _
    field_simp [Chart.m_pos.ne']
    ring
  rw [h, Real.exp_add,Real.exp_log (K_pos (right_sub hb))]

theorem k_init (hb : b ∈ right) : k b b = K b := by
  rw [k_formula hb, sub_self, mul_zero, Real.exp_zero, _root_.mul_one]

theorem k_range (hx : x ∈ domain) (hb : b ∈ right) : 23/100 ≤ k x b ∧ k x b ≤ 1/2 := by
  let z := Chart.m * (Real.log (Q b) - Real.log (Q x))
  have hl : -(1/20) ≤ z := by dsimp [z]; linarith only [log_Q hx (right_sub hb)]
  have hu : z ≤ 1/20 := log_Q (right_sub hb) hx
  have h₁ : 19/20 ≤ Real.exp z := by linarith only [hl, Real.add_one_le_exp z]
  have h₂ : 19/20 ≤ Real.exp (-z) := by linarith only [hu, Real.add_one_le_exp (-z)]
  have h₃ : Real.exp z ≤ 11/10 := by
    have h := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos z).le
    rw [← Real.exp_add,_root_.neg_add_cancel,Real.exp_zero] at h
    linarith
  rw [k_formula hb]
  change 23/100 ≤ K b * Real.exp z ∧ K b * Real.exp z ≤ 1/2
  obtain ⟨h₄,h₅⟩ := K_range (right_sub hb)
  constructor
  · linarith only [mul_le_mul h₄ h₁ (by norm_num) (K_pos (right_sub hb)).le]
  · linarith only [mul_le_mul h₅ h₃ (Real.exp_pos z).le (by norm_num)]

theorem k_bounds (hx : x ∈ domain) (hb : b ∈ right) : 1/10 ≤ k x b ∧ k x b ≤ 1 := by
  obtain ⟨h,h'⟩ := k_range hx hb
  constructor <;> linarith

theorem kx_der (hx : x ∈ domain) (_hb : b ∈ right) :
    HasDerivAt (fun z => k z b) (2*Chart.m*x/Q x*k x b) x := by
  have hh := ((hasDerivAt_const x (f b)).sub
    ((ChordForm.wall_Q_deriv x).log (Q_pos hx).ne')).const_mul Chart.m
  apply hh.exp.congr_deriv
  dsimp only [k,Q,Pi.sub_apply]
  ring

namespace Dens
def U (x b : ℝ) := ((Data.q:ℝ)*(1-Q x)-1+k x b) / ChordForm.delta
def W (x b : ℝ) := (1-(Data.p:ℝ)*(1-Q x)-k x b) / ChordForm.delta

theorem U_range (hx : x ∈ domain) (hb : b ∈ right) : 1/10000 ≤ U x b ∧ U x b ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := qr_range hx
  obtain ⟨h₃,h₄⟩ := k_range hx hb
  unfold U
  rw [le_div_iff₀ ChordForm.delta_pos, div_le_iff₀ ChordForm.delta_pos]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,delta_range.1,delta_range.2]

theorem W_range (hx : x ∈ domain) (hb : b ∈ right) : 1/10000 ≤ W x b ∧ W x b ≤ 1 := by
  obtain ⟨hq,hq'⟩ := Q_range hx
  have h₁ := mul_nonneg (show 0 ≤ (Data.p:ℝ) by linarith only [Chart.p_bounds.1])
    (show 0 ≤ 1-Q x by linarith)
  have h₂ := mul_le_mul Chart.p_bounds.2.le (show 1-Q x ≤ 67/1000 by linarith)
    (by linarith) (by norm_num)
  obtain ⟨h₃,h₄⟩ := k_range hx hb
  unfold W
  rw [le_div_iff₀ ChordForm.delta_pos, div_le_iff₀ ChordForm.delta_pos]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,delta_range.1,delta_range.2]

theorem rad {z : ℝ} (h : 1/10000 ≤ z ∧ z ≤ 1) : 1/100 ≤ Real.sqrt z ∧ Real.sqrt z ≤ 1 := by
  have hp : 0 ≤ z := by linarith only [h.1]
  constructor <;> nlinarith only [h.1,h.2,Real.sq_sqrt hp,Real.sqrt_nonneg z]
end Dens

theorem u_bounds (hx : x ∈ domain) (hb : b ∈ right) : 1/100 ≤ u x b ∧ u x b ≤ 1 :=
  Dens.rad (Dens.U_range hx hb)

theorem w_bounds (hx : x ∈ domain) (hb : b ∈ right) : -1 ≤ w x b ∧ w x b ≤ -1/100 := by
  obtain ⟨h,h'⟩ := Dens.rad (Dens.W_range hx hb)
  change -1 ≤ -Real.sqrt (Dens.W x b) ∧ -Real.sqrt (Dens.W x b) ≤ -1/100
  constructor <;> linarith

theorem u_sq (hx : x ∈ domain) (hb : b ∈ right) :
    (u x b)^2 = ((Data.q:ℝ)*(1-Q x)-1+k x b) / ChordForm.delta :=
  Real.sq_sqrt (le_trans (by norm_num) (Dens.U_range hx hb).1)

theorem w_sq (hx : x ∈ domain) (hb : b ∈ right) :
    (w x b)^2 = (1-(Data.p:ℝ)*(1-Q x)-k x b) / ChordForm.delta := by
  rw [w, neg_sq]
  exact Real.sq_sqrt (le_trans (by norm_num) (Dens.W_range hx hb).1)

end
end MidChord
