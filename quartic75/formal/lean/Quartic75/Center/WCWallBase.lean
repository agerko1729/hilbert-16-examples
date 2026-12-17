import Quartic75.Center.WCData

/-! # The two conics on the wall of the widest short chord -/

namespace WideChord
open Quartic75 Set
open Dyadic
noncomputable section
set_option autoImplicit false

namespace Wall

private lemma cast_range {x y z : ℚ} (h : x ≤ y ∧ y ≤ z) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ z := ⟨Rat.cast_le.mpr h.1,Rat.cast_le.mpr h.2⟩

private lemma d_bd : (2576197811/10^10:ℝ) ≤ Data.d ∧ (Data.d:ℝ) ≤ 2576197812/10^10 := by
  have h := cast_range Data.d_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

private lemma p_bd : (10257523480/10^10:ℝ) ≤ Data.p ∧ (Data.p:ℝ) ≤ 10257523481/10^10 := by
  have h := cast_range Data.p_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

private lemma q_bd : (125318000866/10^10:ℝ) ≤ Data.q ∧ (Data.q:ℝ) ≤ 125318000867/10^10 := by
  have h := cast_range Data.q_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

private lemma t_bd : (1889044941/10^10:ℝ) ≤ Data.t ∧ (Data.t:ℝ) ≤ 1889044942/10^10 := by
  have h := cast_range Data.t_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

private lemma c_bd : (93108925/10^8:ℝ) ≤ Data.c ∧ (Data.c:ℝ) ≤ 93108926/10^8 := by
  have h : 0 < 1+(Data.t:ℝ)^2 := by positivity
  unfold Data.c
  push_cast
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith only [t_bd.1,t_bd.2]

private lemma e_bd : (36479143/10^8:ℝ) ≤ Data.e ∧ (Data.e:ℝ) ≤ 36479144/10^8 := by
  have h : 0 < 1+(Data.t:ℝ)^2 := by positivity
  unfold Data.e
  push_cast
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith only [t_bd.1,t_bd.2]

lemma a_range : 2556894/10^6 ≤ Contact.a ∧ Contact.a ≤ 2556895/10^6 := by
  obtain ⟨pl,pu⟩ := p_bd
  obtain ⟨ql,qu⟩ := q_bd
  obtain ⟨cl,cu⟩ := c_bd
  obtain ⟨el,eu⟩ := e_bd
  have cp : 0 ≤ (Data.c:ℝ) := le_trans (by norm_num) cl
  have ep : 0 ≤ (Data.e:ℝ) := le_trans (by norm_num) el
  have pp : 0 ≤ (Data.p:ℝ) := le_trans (by norm_num) pl
  have qp : 0 ≤ (Data.q:ℝ) := le_trans (by norm_num) ql
  unfold Contact.a
  constructor
  · calc
      _ ≤ (10257523480/10^10:ℝ)*(93108925/10^8)^2+(125318000866/10^10)*(36479143/10^8)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (10257523481/10^10:ℝ)*(93108926/10^8)^2+(125318000867/10^10)*(36479144/10^8)^2 := by gcongr
      _ ≤ _ := by norm_num

lemma b_range : 1006795/10^6 ≤ Contact.b ∧ Contact.b ≤ 1006796/10^6 := by
  obtain ⟨pl,pu⟩ := p_bd
  obtain ⟨ql,qu⟩ := q_bd
  obtain ⟨cl,cu⟩ := c_bd
  obtain ⟨el,eu⟩ := e_bd
  obtain ⟨dl,du⟩ := d_bd
  have cp : 0 ≤ (Data.c:ℝ) := le_trans (by norm_num) cl
  have ep : 0 ≤ (Data.e:ℝ) := le_trans (by norm_num) el
  have dp : 0 ≤ (Data.d:ℝ) := le_trans (by norm_num) dl
  have pq : 0 ≤ (Data.q:ℝ)-Data.p := ChordForm.delta_pos.le
  unfold Contact.b
  constructor
  · calc
      _ ≤ ((125318000866/10^10:ℝ)-10257523481/10^10)*(93108925/10^8)*
        (36479143/10^8)*(2576197811/10^10) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((125318000867/10^10:ℝ)-10257523480/10^10)*(93108926/10^8)*
        (36479144/10^8)*(2576197812/10^10) := by gcongr
      _ ≤ _ := by norm_num

lemma Q0 : 93363204/10^8 ≤ Q 0 ∧ Q 0 ≤ 93363205/10^8 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [d_bd.1,d_bd.2]

lemma K0 : 269908/10^6 ≤ K 0 ∧ K 0 ≤ 269909/10^6 := by
  have e : K 0 = 1 - ((Data.p:ℝ)+Data.q - Contact.a) * (1-Q 0) := by
    rw [Q,Contact.Q,Chart.Q_formula]
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a
    linear_combination -((Data.p:ℝ)+Data.q) * (Data.d:ℝ)^2 * Chart.unit_rotation
  rw [e]
  constructor <;> nlinarith only [Q0.1,Q0.2,p_bd.1,p_bd.2,q_bd.1,q_bd.2,a_range.1,a_range.2]

lemma Q_eq (x : ℝ) : Q x = Q 0 - x^2 := by
  simp only [Q,Contact.Q,Chart.Q_formula]
  ring

lemma K_eq (x : ℝ) : K x = K 0 + 2*Contact.b*x - Contact.a*x^2 := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
  ring

end Wall

variable {x y b : ℝ}

theorem Q_bounds (hx : x ∈ domain) : 1/100 ≤ Q x ∧ Q x ≤ 1 := by
  rw [Wall.Q_eq]
  constructor <;> nlinarith only [hx.1,hx.2,Wall.Q0.1,Wall.Q0.2,sq_nonneg x]

theorem K_bounds (hx : x ∈ domain) : 1/100 ≤ K x ∧ K x ≤ 1 := by
  refine ⟨?_,Chart.K_upper x (-Data.d)⟩
  have ha := mul_le_mul_of_nonneg_right Wall.a_range.2 (sq_nonneg x)
  rw [Wall.K_eq]
  nlinarith only [ha,hx.1,hx.2,Wall.K0.1,Wall.b_range.1,Wall.b_range.2]

theorem Q_pos (hx : x ∈ domain) : 0 < Q x := lt_of_lt_of_le (by norm_num) (Q_bounds hx).1
theorem K_pos (hx : x ∈ domain) : 0 < K x := lt_of_lt_of_le (by norm_num) (K_bounds hx).1

theorem Q_dist (hx : x ∈ domain) (hy : y ∈ domain) : |Q x-Q y| ≤ |x-y| := by
  rw [Wall.Q_eq x,Wall.Q_eq y,show (Q 0 - x^2) - (Q 0 - y^2) = -(x+y)*(x-y) by ring,
    abs_mul,abs_neg]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ?_)
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem Q_left (hx : x ∈ left) : Q x ∈ span := by
  rw [Wall.Q_eq]
  constructor <;> nlinarith only [hx.1,hx.2,Wall.Q0.1,Wall.Q0.2]

lemma Wall.Q_right_bounds (hb : b ∈ right) : 9253226/10^7 ≤ Q b ∧ Q b ≤ 9253231/10^7 := by
  rw [Wall.Q_eq]
  constructor <;> nlinarith only [hb.1,hb.2,Wall.Q0.1,Wall.Q0.2]

lemma Wall.K_right_bounds (hb : b ∈ right) : 43220/10^5 ≤ K b ∧ K b ≤ 43223/10^5 := by
  have ha := mul_le_mul_of_nonneg_right Wall.a_range.1 (sq_nonneg b)
  have ha' := mul_le_mul_of_nonneg_right Wall.a_range.2 (sq_nonneg b)
  rw [Wall.K_eq]
  constructor <;> nlinarith only [ha,ha',hb.1,hb.2,Wall.K0.1,Wall.K0.2,Wall.b_range.1,Wall.b_range.2]

theorem Q_right (hb : b ∈ right) : Q b ∈ span := by
  obtain ⟨hl,hu⟩ := Wall.Q_right_bounds hb
  constructor <;> linarith only [hl,hu]

theorem ordered (hx : x ∈ left) (hb : b ∈ right) : Q b < Q x := by
  rw [Wall.Q_eq b,Wall.Q_eq x]
  nlinarith only [hx.1,hx.2,hb.1,hb.2]

theorem f_der (hx : x ∈ domain) : HasDerivAt f (df x) x := by
  have h : HasDerivAt K (2*(Contact.b-Contact.a*x)) x := by
    apply (ChordForm.K_deriv (ChordForm.wallU_deriv x) (ChordForm.wallW_deriv x)).congr_deriv
    unfold Aux.dK ChordForm.wallU ChordForm.wallW Aux.U Aux.W Contact.b Contact.a
    ring
  apply (((ChordForm.wall_Q_deriv x).log (Q_pos hx).ne').add
    ((h.log (K_pos hx).ne').div_const Chart.m)).congr_deriv
  unfold df
  rw [div_div,mul_comm (K x)]

end
end WideChord
