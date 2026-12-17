import Quartic75.Exterior.EPNominalData

/-! # Uniqueness of the two turns and the two negative wall contacts -/
namespace Peak75.Nominal
open Quartic75 Dyadic
noncomputable section
set_option autoImplicit false
variable {F a b l r x y : ℝ}

private theorem no_three {P : ℝ → Prop} {D : ℝ → ℝ}
    (ht : ∀ {x y : ℝ}, P x → P y → y ≠ x → 0 < (y-x)*D x)
    {a b c : ℝ} (ha : P a) (hb : P b) (hc : P c) (hab : a < b) (hbc : b < c) : False := by
  rcases le_total 0 (D b) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab.le) h).not_gt (ht hb ha hab.ne)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc.le) h).not_gt (ht hb hc hbc.ne')

private theorem roots {P : ℝ → Prop}
    (h : ∀ {a b c : ℝ}, P a → P b → P c → a < b → b < c → False)
    (ha : P a) (hb : P b) (hab : a < b) (hx : P x) : x = a ∨ x = b := by
  rcases lt_trichotomy x a with t | rfl | t
  · exact (h hx ha hb t hab).elim
  · exact Or.inl rfl
  rcases lt_trichotomy x b with u | rfl | u
  · exact (h ha hx hb t u).elim
  · exact Or.inr rfl
  · exact (h ha hb hx hab u).elim

private theorem ordered_eq (ha : x = a ∨ x = b) (hb : y = a ∨ y = b)
    (ht : x < y) (hu : a < b) : (x,y) = (a,b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ ht).elim
  · rfl
  · exact (hu.not_gt ht).elim
  · exact (lt_irrefl _ ht).elim

private theorem log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y-Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

private def turn (F z : ℝ) := 0 < z ∧ q*(1-z)-1 = kAt F z

private theorem tangent_turn (hx : turn F x) (hy : turn F y) (hn : y ≠ x) :
    0 < (y-x)*(Chart.m/x-q/kAt F x) := by
  have h : Real.log y-Real.log x < (y-x)/x := by
    rw [← Real.log_div hy.1.ne' hx.1.ne',sub_div,div_self hx.1.ne']
    exact Real.log_lt_sub_one_of_pos (div_pos hy.1 hx.1)
      (by intro he;exact hn ((div_eq_one_iff_eq hx.1.ne').mp he))
  have hg := log_bound (kAt_pos F x) (kAt_pos F y)
  have he : kAt F y - kAt F x = -(y-x)*q := by rw [← hx.2,← hy.2]; ring
  rw [he] at hg
  simp only [kAt,Real.log_exp] at hg
  unfold kAt
  have hh := mul_lt_mul_of_pos_left h Chart.m_pos
  simp only [div_eq_mul_inv] at hh hg ⊢
  linarith only [hh,hg]

theorem Turns.root (T : Turns F a b) (hx : 0 < x) (he : q*(1-x)-1 = kAt F x) :
    x = a ∨ x = b :=
  roots (no_three (P:=turn F) (D:=fun x => Chart.m/x-q/kAt F x) tangent_turn)
    ⟨T.pos,T.lo⟩ ⟨T.pos.trans T.order,T.hi⟩ T.order ⟨hx,he⟩

theorem Turns.eq (T : Turns F a b) : turns F = (a,b) := by
  have S : Turns F (turns F).1 (turns F).2 := Classical.epsilon_spec (p:=fun p : ℝ×ℝ =>
    Turns F p.1 p.2) ⟨(a,b),T⟩
  exact ordered_eq (T.root S.pos S.lo) (T.root (S.pos.trans S.order) S.hi) S.order T.order

private def ca := Contact.b/Contact.a
private def cb := Real.sqrt (ca^2+Kcut 0/Contact.a)
private def right (x : ℝ) := ca+cb-x
private def left (x : ℝ) := ca-cb-x

private theorem factor (x : ℝ) : -Kcut x = Contact.a*right x*left x := by
  have ha := Contact.a_pos
  have h0 : 0 < Kcut 0 := lt_trans (by norm_num) Chart.wall_at_zero.2
  have hb : cb^2 = ca^2+Kcut 0/Contact.a := Real.sq_sqrt (by positivity)
  have he : Kcut x = Kcut 0+2*Contact.b*x-Contact.a*x^2 := by
    unfold Kcut Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
    ring
  rw [he,right,left,show Contact.a*(ca+cb-x)*(ca-cb-x) = Contact.a*((ca-x)^2-cb^2) by ring,
    hb,ca]
  field_simp
  ring

private def endpoint (F x : ℝ) := x < 0 ∧ 0 < Q x ∧ Kcut x < 0 ∧ Contact.height x = F

private theorem factors (hx : endpoint F x) : 0 < left x ∧ 0 < right x := by
  have hb : 0 < Contact.b := by
    unfold Contact.b
    have hp : 0 < (Data.q:ℝ) - Data.p := Dyadic.ChordForm.delta_pos
    have hc : 0 < (Data.c:ℝ) := Coords.c_pos
    have he : 0 < (Data.e:ℝ) := Coords.e_pos
    have hd : 0 < (Data.d:ℝ) := lt_trans (by norm_num) d_bounds.1
    positivity
  have ha := Contact.a_pos
  have hr : 0 < right x := sub_pos.mpr (hx.1.trans
    (add_pos_of_pos_of_nonneg (div_pos hb ha) (Real.sqrt_nonneg _)))
  have he : 0 < Contact.a*right x*left x := by rw [← factor]; exact neg_pos.mpr hx.2.2.1
  exact ⟨pos_of_mul_pos_right he (mul_pos ha hr).le,hr⟩

private theorem logs (hx : endpoint F x) :
    Chart.m*Real.log (Q x)+Real.log (right x)+Real.log (left x) =
      Chart.m*F-Real.log Contact.a := by
  have he := hx.2.2.2
  change Real.log (Q x)+Real.log (Kcut x)/Chart.m = F at he
  obtain ⟨hl,hr⟩ := factors hx
  have ha := Contact.a_pos
  rw [← Real.log_neg_eq_log (Kcut x),factor,Real.log_mul (mul_pos ha hr).ne' hl.ne',
    Real.log_mul ha.ne' hr.ne'] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

private def lineSlope (x : ℝ) := Chart.m*(-2*x)/Q x-1/right x-1/left x

private theorem tangent_line (hx : endpoint F x) (hy : endpoint F y) (hn : y ≠ x) :
    0 < (y-x)*lineSlope x := by
  have hr := log_bound (factors hx).2 (factors hy).2
  have hl := log_bound (factors hx).1 (factors hy).1
  rw [show right y-right x = -(y-x) by unfold right; ring] at hr
  rw [show left y-left x = -(y-x) by unfold left; ring] at hl
  have hq := log_bound hx.2.1 hy.2.1
  have he : Q y-Q x < (y-x)*(-2*x) := by
    simp only [Q,Contact.Q,Chart.Q_formula]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have hu := mul_lt_mul_of_pos_left (hq.trans_lt (div_lt_div_of_pos_right he hx.2.1)) Chart.m_pos
  unfold lineSlope
  simp only [div_eq_mul_inv] at hr hl hu ⊢
  linarith only [logs hx,logs hy,hr,hl,hu]

theorem Contacts.root (T : Contacts F l r) (hn : x < 0)
    (hp : 0 < Q x ∧ Kcut x < 0) (he : Contact.height x = F) : x = l ∨ x = r :=
  roots (no_three (P:=endpoint F) (D:=lineSlope) tangent_line)
    ⟨T.order.trans T.neg,T.left.1,T.left.2,T.lo⟩ ⟨T.neg,T.right.1,T.right.2,T.hi⟩
    T.order ⟨hn,hp.1,hp.2,he⟩

theorem Contacts.eq (T : Contacts F l r) : contacts F = (l,r) := by
  have S : Contacts F (contacts F).1 (contacts F).2 := Classical.epsilon_spec
    (p:=fun p : ℝ×ℝ => Contacts F p.1 p.2) ⟨(l,r),T⟩
  exact ordered_eq (T.root (S.order.trans S.neg) S.left S.lo)
    (T.root S.neg S.right S.hi) S.order T.order

end
end Peak75.Nominal

