import Quartic75.ChartBounds

/-! # The central tangency and its uniqueness -/

namespace Dyadic.Contact
open Quartic75 Set
noncomputable section

def Q (x : ℝ) : ℝ := Chart.Q x (-Data.d)
def K (x : ℝ) : ℝ := Chart.K x (-Data.d)
def a : ℝ := Data.p * (Data.c : ℝ)^2 + Data.q * (Data.e : ℝ)^2
def b : ℝ := ((Data.q : ℝ) - Data.p) * Data.c * Data.e * Data.d
def R (x : ℝ) : ℝ := Q x * (b - a*x) - Chart.m*x*K x
def height (x : ℝ) : ℝ := Real.log (Q x) + Real.log (K x) / Chart.m

private lemma Q_eq (x : ℝ) : Q x = 1 - x^2 - (Data.d:ℝ)^2 := by
  rw [Q, Chart.Q_formula, neg_sq]

private lemma K_eq (x : ℝ) :
    K x = 1 - (Data.p * (Data.e:ℝ)^2 + Data.q * (Data.c:ℝ)^2) * (Data.d:ℝ)^2
      + 2*b*x - a*x^2 := by
  unfold K Chart.K Aux.K Aux.W Aux.U a b
  ring

lemma a_pos : 0 < a := by
  have hp : (0:ℝ) < Data.p := lt_trans (by norm_num) Chart.p_bounds.1
  have hq : (0:ℝ) < Data.q := lt_trans (by norm_num) Chart.q_bounds.1
  have hc : (0:ℝ) < Data.c := by exact_mod_cast Data.rotation_positive.1
  unfold a
  positivity

private lemma stationary {x y : ℝ} (hx : 0 < Q x) (hk : 0 < K x)
    (hr : R x = 0) :
    (Q y / Q x - 1) + (K y / K x - 1) / Chart.m =
      -(y-x)^2 * (1 / Q x + a / (K x * Chart.m)) := by
  have qp : Q y = Q x - 2*x*(y-x) - (y-x)^2 := by rw [Q_eq,Q_eq]; ring
  have kp : K y = K x + 2*(b-a*x)*(y-x) - a*(y-x)^2 := by rw [K_eq,K_eq]; ring
  have hm := Chart.m_pos
  rw [qp,kp]
  unfold R at hr
  field_simp
  linear_combination 2 * (y-x) * hr

/-- A stationary point gives a strict quadratic upper bound at every
admissible central point of the wall. -/
theorem majorant {x y : ℝ} (hx : 0 < Q x) (hk : 0 < K x)
    (hr : R x = 0) (hy : 0 < Q y) (hy' : 0 < K y) :
    height y ≤ height x - (y-x)^2 * (1 / Q x + a / (K x * Chart.m)) := by
  have hq := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hk' := Real.log_le_sub_one_of_pos (div_pos hy' hk)
  rw [Real.log_div hy.ne' hx.ne'] at hq
  rw [Real.log_div hy'.ne' hk.ne'] at hk'
  have he := add_le_add hq (div_le_div_of_nonneg_right hk' Chart.m_pos.le)
  rw [stationary hx hk hr, sub_div] at he
  unfold height
  linarith only [he]

theorem unique_max {x : ℝ} (hq : 0 < Q x) (hk : 0 < K x) (hr : R x = 0) :
    height x = Chart.T ∧
    ∀ y, 0 < Q y → 0 < K y → height y = Chart.T → y = x := by
  have ha := a_pos
  have hm := Chart.m_pos
  have hp : 0 < 1 / Q x + a / (K x * Chart.m) := by positivity
  have ht : height x = Chart.T := by
    symm
    unfold Chart.T
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, hq, hk, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, hy', rfl⟩
    exact (majorant hq hk hr hy hy').trans (sub_le_self _ (mul_nonneg (sq_nonneg _) hp.le))
  refine ⟨ht, ?_⟩
  intro y hy hy' he
  by_contra hn
  have ht' := majorant hq hk hr hy hy'
  have hs := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hp
  linarith only [ht, he, ht', hs]

lemma admissible {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/200) :
    0 < Q x ∧ 0 < K x := by
  have hd := Chart.d_bounds
  have hq : 93/100 < Q x := by
    rw [Q_eq]
    nlinarith only [hd.1,hd.2,hl,hu]
  have hu' : (Data.p:ℝ) ≤ 13 := by linarith only [Chart.p_bounds.2]
  have hw' : (Data.q:ℝ) ≤ 13 := by linarith only [Chart.q_bounds.2]
  refine ⟨by linarith only [hq], ?_⟩
  unfold Q Chart.Q Aux.Q at hq
  unfold K Chart.K Aux.K
  nlinarith only [hq,
    mul_le_mul_of_nonneg_right hu' (sq_nonneg (Aux.U x (-Data.d))),
    mul_le_mul_of_nonneg_right hw' (sq_nonneg (Aux.W x (-Data.d)))]

theorem bracket {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1/200)
    (hL : 0 < R l) (hU : R u < 0) :
    ∃ x ∈ Ioo l u, 0 < Q x ∧ 0 < K x ∧ R x = 0 ∧ height x = Chart.T ∧
      ∀ y, 0 < Q y → 0 < K y → height y = Chart.T → y = x := by
  have hc : Continuous R := by
    unfold R Q K Chart.Q Chart.K Aux.Q Aux.K Aux.U Aux.W
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo' hlu.le hc.continuousOn ⟨hU,hL⟩
  obtain ⟨hq,hk⟩ := admissible (hl.trans hx.1.le) (hx.2.le.trans hu)
  exact ⟨x,hx,hq,hk,he,unique_max hq hk he⟩

/-! Positive-coefficient parts of a homogeneous multiple of the cubic.
The extra variable s allows integer evaluation without any divisions. -/

def ap (s p q t : ℝ) := p*(s^4+t^4) + 4*q*t^2*s^2
def an (s p t : ℝ) := 2*p*t^2*s^2
def bp (s p q d t : ℝ) := 2*s*t*d*(q*s^2+p*t^2)

def posPart (s x p q d t m : ℝ) : ℝ :=
  (s^2 * (bp s p q d t + x*an s p t)
    + (x^2+d^2) * (bp s q p d t + x*ap s p q t)) * s +
    m*x*(x^2*ap s p q t + d^2*ap s q p t + 2*x*bp s q p d t)

def negPart (s x p q d t m : ℝ) : ℝ :=
  (s^2 * (bp s q p d t + x*ap s p q t)
    + (x^2+d^2) * (bp s p q d t + x*an s p t)) * s +
    m*x*((s^2+t^2)^2*s^3 + x^2*an s p t + d^2*an s q t + 2*x*bp s p q d t)

set_option maxHeartbeats 1000000 in
lemma part_eq (s x : ℝ) :
    posPart s (s*x) (s*Data.p) (s*Data.q) (s*Data.d) (s*Data.t) (s*Chart.m)
      - negPart s (s*x) (s*Data.p) (s*Data.q) (s*Data.d) (s*Data.t) (s*Chart.m)
    = s^9 * (1+(Data.t:ℝ)^2)^2 * R x := by
  rw [R, Q_eq, K_eq]
  unfold a b Data.c Data.e
  push_cast
  unfold posPart negPart ap an bp
  field_simp
  ring

lemma part_le {s x p q d t m p' q' d' t' m' : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (pp : p ≤ p') (pq : q ≤ q') (pd : d ≤ d') (pt : t ≤ t') (pm : m ≤ m') :
    posPart s x p q d t m ≤ posPart s x p' q' d' t' m' ∧
    negPart s x p q d t m ≤ negPart s x p' q' d' t' m' := by
  have := hp.trans pp
  have := hq.trans pq
  have := hd.trans pd
  have := ht.trans pt
  have := hm.trans pm
  unfold posPart negPart ap an bp
  constructor <;> gcongr

end
end Dyadic.Contact
