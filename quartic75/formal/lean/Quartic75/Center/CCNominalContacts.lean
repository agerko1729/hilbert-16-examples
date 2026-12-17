import Quartic75.Center.CCData
import Quartic75.Flow.UMPrimitive

/-!
# Central wall contacts at arbitrary admissible energies

The two contacts may have either sign in the wall abscissa. The
strict tangent inequality is the one in DYForm. Here it is used
on the entire interval of positive conics.
-/

namespace Center75.Nominal
open Quartic75 Dyadic Set
open Dyadic.ChordForm (wallPsi wallU wallW)
open Cap75.Nominal.Oval (potential)
noncomputable section
set_option autoImplicit false

private theorem strict_tangent {x y : ℝ} (hq : 0 < Contact.Q x) (hk : 0 < Contact.K x)
    (hq' : 0 < Contact.Q y) (hk' : 0 < Contact.K y) (hxy : y ≠ x) :
    Contact.height y < Contact.height x +
      (y-x) * (2 * Contact.R x / (Contact.Q x * Contact.K x * Chart.m)) := by
  have hm := Chart.m_pos
  have ha := Contact.a_pos
  have qp : Contact.Q y = Contact.Q x - 2*x*(y-x) - (y-x)^2 := by
    simp only [Contact.Q, Chart.Q_formula]
    ring
  have kp : Contact.K y = Contact.K x + 2*(Contact.b-Contact.a*x)*(y-x) -
      Contact.a*(y-x)^2 := by
    unfold Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
    ring
  have hid : (Contact.Q y / Contact.Q x - 1) + (Contact.K y / Contact.K x - 1) / Chart.m =
      (y-x) * (2 * Contact.R x / (Contact.Q x * Contact.K x * Chart.m)) -
      (y-x)^2 * (1 / Contact.Q x + Contact.a / (Contact.K x * Chart.m)) := by
    rw [qp, kp, Contact.R]
    field_simp
    ring
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hp : 0 < (y-x)^2 * (1 / Contact.Q x + Contact.a / (Contact.K x * Chart.m)) :=
    by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq' hq)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hk' hk)
  rw [Real.log_div hq'.ne' hq.ne'] at h1
  rw [Real.log_div hk'.ne' hk.ne'] at h2
  have hh := add_le_add h1 (div_le_div_of_nonneg_right h2 hm.le)
  rw [hid, sub_div] at hh
  unfold Contact.height
  linarith only [hh, hp]

private theorem height_between {x y z H : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : 0 < Contact.Q x ∧ 0 < Contact.K x) (hy : 0 < Contact.Q y ∧ 0 < Contact.K y)
    (hz : 0 < Contact.Q z ∧ 0 < Contact.K z)
    (hl : H ≤ Contact.height x) (hr : H ≤ Contact.height z) :
    H < Contact.height y := by
  rcases le_total 0 (2 * Contact.R y / (Contact.Q y * Contact.K y * Chart.m)) with hp | hn
  · have ht := strict_tangent hy.1 hy.2 hx.1 hx.2 hxy.ne
    linarith only [ht, hl, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy.le) hp]
  · have ht := strict_tangent hy.1 hy.2 hz.1 hz.2 hyz.ne'
    linarith only [ht, hr, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz.le) hn]


structure Contacts (h a b : ℝ) : Prop where
  a_lt : a < xi
  b_gt : xi < b
  apos : 0 < Contact.Q a ∧ 0 < Contact.K a
  bpos : 0 < Contact.Q b ∧ 0 < Contact.K b
  left : Contact.height a = Chart.T - h
  right : Contact.height b = Chart.T - h

variable {h a b x : ℝ}

theorem Contacts.ab (q : Contacts h a b) : a < b := q.a_lt.trans q.b_gt

private theorem segment_pos {A B C : ℝ} (ha : a < b) (hx : x ∈ Icc a b)
    (hA : 0 < A) (hB : 0 < B)
    (hc : (b-x)*A + (x-a)*B ≤ (b-a)*C) : 0 < C := by
  have hu : 0 < (b-x)*A + (x-a)*B := by
    rcases hx.1.eq_or_lt with e|e
    · rw [← e,sub_self,zero_mul,add_zero]
      exact mul_pos (sub_pos.mpr ha) hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) hA.le)
        (mul_pos (sub_pos.mpr e) hB)
  exact pos_of_mul_pos_right (hu.trans_le hc) (sub_nonneg.mpr ha.le)

theorem Contacts.pos (q : Contacts h a b) (hx : x ∈ Icc a b) :
    0 < Contact.Q x ∧ 0 < Contact.K x := by
  have hs : 0 ≤ (b-a)*(x-a)*(b-x) := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr q.ab.le) (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2)
  refine ⟨segment_pos q.ab hx q.apos.1 q.bpos.1 ?_,segment_pos q.ab hx q.apos.2 q.bpos.2 ?_⟩
  · have he : (b-a)*Contact.Q x - ((b-x)*Contact.Q a + (x-a)*Contact.Q b) =
        (b-a)*(x-a)*(b-x) := by
      simp only [Contact.Q,Chart.Q_formula]
      ring
    exact sub_nonneg.mp (he.symm ▸ hs)
  · have he : (b-a)*Contact.K x - ((b-x)*Contact.K a + (x-a)*Contact.K b) =
        (b-a)*(x-a)*(b-x)*Contact.a := by
      unfold Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a
      ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hs Contact.a_pos.le)

theorem Contacts.above (q : Contacts h a b) (hx : x ∈ Ioo a b) :
    Chart.T-h < Contact.height x :=
  height_between hx.1 hx.2 q.apos (q.pos (Ioo_subset_Icc_self hx)) q.bpos q.left.ge q.right.ge

theorem Contacts.inside (q : Contacts h a b) (hx : 0 < Contact.Q x ∧ 0 < Contact.K x)
    (hf : Chart.T-h ≤ Contact.height x) : x ∈ Icc a b := by
  constructor
  · by_contra! hxa
    exact q.left.not_gt (height_between hxa q.ab hx q.apos q.bpos hf q.right.ge)
  · by_contra! hbx
    exact q.right.not_gt (height_between q.ab hbx q.apos q.bpos hx q.left.ge hf)

theorem Contacts.roots (q : Contacts h a b) (hx : 0 < Contact.Q x ∧ 0 < Contact.K x) :
    Contact.height x = Chart.T-h ↔ x = a ∨ x = b := by
  constructor
  · intro he
    obtain ⟨hl,hr⟩ := q.inside hx he.ge
    rcases hl.eq_or_lt with h1|h1
    · exact .inl h1.symm
    rcases hr.eq_or_lt with h2|h2
    · exact .inr h2
    exact (he.not_gt (q.above ⟨h1,h2⟩)).elim
  · rintro (rfl|rfl)
    · exact q.left
    · exact q.right

theorem Contacts.unique (q : Contacts h a b) {a' b' : ℝ} (q' : Contacts h a' b') :
    a = a' ∧ b = b' := by
  exact ⟨((q'.roots q.apos).mp q.left).resolve_right (q.a_lt.trans q'.b_gt).ne,
    ((q'.roots q.bpos).mp q.right).resolve_left (q'.a_lt.trans q.b_gt).ne'⟩

/-- The wall runs from left to right and the oriented level integral
    has endpoint order right to left. -/
def boundary (h a b : ℝ) :=
  (∫ x in a..b, wallPsi x) + potential (Chart.T-h) (wallU a) (wallW a) -
    potential (Chart.T-h) (wallU b) (wallW b)

def ends (h : ℝ) := Classical.epsilon (fun p : ℝ × ℝ => Contacts h p.1 p.2)
def test (h : ℝ) := boundary h (ends h).1 (ends h).2

theorem Contacts.endpoints (q : Contacts h a b) : ends h = (a,b) := by
  have ht : Contacts h (ends h).1 (ends h).2 :=
    Classical.epsilon_spec (p := fun p : ℝ × ℝ => Contacts h p.1 p.2) ⟨(a,b),q⟩
  obtain ⟨hl,hr⟩ := ht.unique q
  exact Prod.ext hl hr

theorem Contacts.test_eq (q : Contacts h a b) : test h = boundary h a b := by
  rw [test,q.endpoints]

#print axioms Contacts.test_eq
end
end Center75.Nominal

