import Quartic77.Exterior.AnnularTile
import Quartic77.Flow.Base
import Quartic77.Flow.Chord
import Quartic77.Exterior.PeakBasis
import Quartic77.Exterior.PeakEnergy
import Quartic77.Exterior.PeakShape
import Quartic77.Exterior.PeakScalar

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPNominalData, EPNominalRoots, EPNominalPath, EPNominalArc, EPNominalGraph, EPNominalSigns, EPNominalAngles, EPNominalContour, EPNominal. -/

/-! # Signed peak tests in the Q coordinate -/
namespace Peak77.Nominal
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open ChordForm (wallU wallW wallPsi primitive delta H₁ H₂)
noncomputable section
set_option autoImplicit false

abbrev Q := Contact.Q
abbrev Kcut := Contact.K
def kAt (F z : ℝ) := Real.exp (Chart.m*(F-Real.log z))
def uAbs (F z : ℝ) := Real.sqrt ((q*(1-z)-1-kAt F z)/delta)
def wAbs (F z : ℝ) := Real.sqrt ((1-p+p*z+kAt F z)/delta)
def uD (F z : ℝ) := H₂ z*uAbs F z/(z^2*kAt F z)
def wD (F z : ℝ) := H₁ z*wAbs F z/(z^2*kAt F z)
def base (u w : ℝ) := primitive u w - (Data.g:ℝ)*Chart.m/Aux.Q u w
def wallBase (x : ℝ) := base (wallU x) (wallW x)

def upper (F a b : ℝ) := -2 * (∫ z in a..b, uD F z)

def lower (F a b l r : ℝ) :=
  (∫ t in l..r, wallPsi t) + wallBase l - wallBase r +
  (∫ z in a..b, uD F z) + (∫ z in Q r..b, uD F z) +
  (∫ z in a..Q l, uD F z) + (∫ z in Q l..Q r, wD F z)

structure Turns (F a b : ℝ) : Prop where
  pos : 0 < a
  order : a < b
  lo : q*(1-a)-1 = kAt F a
  hi : q*(1-b)-1 = kAt F b

structure Contacts (F l r : ℝ) : Prop where
  order : l < r
  neg : r < 0
  left : 0 < Q l ∧ Kcut l < 0
  right : 0 < Q r ∧ Kcut r < 0
  lo : Contact.height l = F
  hi : Contact.height r = F

def turns (F : ℝ) : ℝ × ℝ := Classical.epsilon (fun t : ℝ × ℝ => Turns F t.1 t.2)
def contacts (F : ℝ) : ℝ × ℝ := Classical.epsilon (fun t : ℝ × ℝ => Contacts F t.1 t.2)

def test (j : Bool) (h : ℝ) :=
  let F := F0-h
  if j then upper F (turns F).1 (turns F).2
  else lower F (turns F).1 (turns F).2 (contacts F).1 (contacts F).2

theorem kAt_pos (F z : ℝ) : 0 < kAt F z := Real.exp_pos _

end
end Peak77.Nominal

/-! # Uniqueness of the two turns and the two negative wall contacts -/
namespace Peak77.Nominal
open Quartic77.Fixed Quartic77.Fixed.Dyadic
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
  have h0 : 0 < Kcut 0 := by
    rw [show Kcut 0 = Annular77.k0 by
      unfold Kcut Contact.K Chart.K Aux.K Aux.U Aux.W Annular77.k0
      change 1-p*(c*0-e*(-d))^2-q*(e*0+c*(-d))^2 = 1-(p*e^2+q*c^2)*d^2
      ring]
    exact lt_of_lt_of_le (by norm_num) Annular77.Coords.k0_bounds.1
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
    have hp : 0 < (Data.q:ℝ) - Data.p := Quartic77.Fixed.Dyadic.ChordForm.delta_pos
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
end Peak77.Nominal

/-! # Integrating signed walls and level arcs of a peak -/

noncomputable section
namespace Peak77.Nominal
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (psi df wallU wallW wallPsi wallU_deriv wallW_deriv)
open scoped Topology
set_option autoImplicit false

/-- Abscissa, rotated coordinates and regularity along a peak. -/
structure Curve where
  x : ℝ → ℝ
  u : ℝ → ℝ
  w : ℝ → ℝ
  x_smooth : ∀ s, ContDiffAt ℝ 1 x s
  u_smooth : ∀ s, ContDiffAt ℝ 1 u s
  w_smooth : ∀ s, ContDiffAt ℝ 1 w s
  pos : ∀ s, 0 < Aux.Q (u s) (w s) ∧ Aux.K (u s) (w s) < 0

def Curve.z (p : Curve) (s : ℝ) := Aux.Q (p.u s) (p.w s)
def Curve.pull (p : Curve) (s : ℝ) :=
  psi (p.x s) (p.u s) (p.w s) (deriv p.u s) (deriv p.w s)

private theorem deriv_cont {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x :=
  (hf.derivWithin (m := 0) (by simp)).continuousAt

theorem Curve.z_smooth (p : Curve) (s : ℝ) : ContDiffAt ℝ 1 p.z s :=
  (contDiffAt_const.sub ((p.u_smooth s).pow 2)).sub ((p.w_smooth s).pow 2)

theorem Curve.pull_cont (p : Curve) : Continuous p.pull := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hx := (p.x_smooth s).continuousAt
  have hu := (p.u_smooth s).continuousAt
  have hw := (p.w_smooth s).continuousAt
  have hi := deriv_cont (p.u_smooth s)
  have hj := deriv_cont (p.w_smooth s)
  obtain ⟨hq,hk⟩ := p.pos s
  have hm := Chart.m_pos
  have hq' : ContinuousAt (fun x => Aux.Q (p.u x) (p.w x)) s :=
    (p.z_smooth s).continuousAt
  have hk' : ContinuousAt (fun x => Aux.K (p.u x) (p.w x)) s := by
    unfold Aux.K
    fun_prop
  have he := hk.ne
  unfold Curve.pull psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := first | positivity | assumption | exact mul_ne_zero hq.ne' he)

variable {v l r i j : ℝ}

/-- A change of variable on the closed interval, with the pullback
    identity required only in its interior. -/
private theorem subst {F q G : ℝ → ℝ} (hij : i ≤ j)
    (hq : ∀ s, ContDiffAt ℝ 1 q s) (hc : ∀ s ∈ Icc i j, ContinuousAt G (q s))
    (he : ∀ s ∈ Ioo i j, F s = G (q s) * deriv q s) :
    (∫ s in i..j, F s) = (∫ z in q i..q j, G z) ∧
      IntervalIntegrable G volume (q i) (q j) := by
  have hg : ContinuousOn G (q '' uIcc i j) := by
    rw [uIcc_of_le hij]
    rintro _ ⟨s,hs,rfl⟩
    exact (hc s hs).continuousWithinAt
  refine ⟨?_, (hg.mono (intermediate_value_uIcc
    (fun s _ => (hq s).continuousAt.continuousWithinAt))).intervalIntegrable⟩
  rw [← intervalIntegral.integral_comp_mul_deriv'
    (fun s _ => (hq s).differentiableAt_one.hasDerivAt)
    (fun s _ => (deriv_cont (hq s)).continuousWithinAt) hg]
  simp only [intervalIntegral.integral_of_le hij, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo he

private theorem wall_cont {s : ℝ} (hq : 0 < Q s) (hk : Kcut s < 0) : ContinuousAt wallPsi s := by
  have hu := (wallU_deriv s).continuousAt
  have hw := (wallW_deriv s).continuousAt
  have hz : ContinuousAt (fun x => Aux.Q (wallU x) (wallW x)) s := by unfold Aux.Q; fun_prop
  have ht : ContinuousAt (fun x => Aux.K (wallU x) (wallW x)) s := by unfold Aux.K; fun_prop
  have hq' : Aux.Q (wallU s) (wallW s) ≠ 0 := hq.ne'
  have hk' : Aux.K (wallU s) (wallW s) ≠ 0 := hk.ne
  have he := mul_ne_zero hq' hk'
  unfold wallPsi psi df Aux.omega Aux.A1 Aux.A2 Aux.dQ Aux.dK Aux.T
  fun_prop (disch := assumption)

/-- Integration along an arbitrary parametrized piece of the wall. -/
theorem Curve.wall (p : Curve) (hij : i ≤ j)
    (h : ∀ s ∈ Icc i j, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s)) :
    (∫ s in i..j, p.pull s) = ∫ x in p.x i..p.x j, wallPsi x := by
  have hc (s : ℝ) (hs : s ∈ Icc i j) : ContinuousAt wallPsi (p.x s) := by
    have hp := p.pos s
    rw [(h s hs).1,(h s hs).2] at hp
    exact wall_cont hp.1 hp.2
  apply And.left (subst hij p.x_smooth hc ?_)
  intro s hs
  obtain ⟨hu,hw⟩ := h s (Ioo_subset_Icc_self hs)
  have hn : ∀ᶠ t in 𝓝 s, t ∈ Icc i j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  have hu' := ((wallU_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.u =ᶠ[𝓝 s] wallU ∘ p.x from hn.mono (fun t ht => (h t ht).1))
  have hw' := ((wallW_deriv (p.x s)).comp s
    (p.x_smooth s).differentiableAt_one.hasDerivAt).congr_of_eventuallyEq
      (show p.w =ᶠ[𝓝 s] wallW ∘ p.x from hn.mono (fun t ht => (h t ht).2))
  unfold Curve.pull wallPsi
  rw [hu,hw,hu'.deriv,hw'.deriv]
  unfold psi df Aux.omega Aux.dQ Aux.dK
  ring

end Peak77.Nominal
end

/-! # Integrating an arc of fixed signs on a negative level -/
namespace Peak77.Nominal
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (delta H₁ H₂ height)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {x y u w F : ℝ}

theorem kAt_eq (hk : Aux.K u w < 0) (he : height u w = F) :
    kAt F (Aux.Q u w) = -Aux.K u w := by
  rw [kAt,← he,height,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',
    ← Real.log_neg_eq_log (Aux.K u w),Real.exp_log (neg_pos.mpr hk)]

theorem axis_eq (hk : Aux.K u w < 0) (he : height u w = F) :
    uAbs F (Aux.Q u w) = |u| ∧ wAbs F (Aux.Q u w) = |w| := by
  have hd := ChordForm.delta_pos.ne'
  have hu : (q*(1-Aux.Q u w)-1+Aux.K u w)/delta = u^2 := by
    rw [div_eq_iff hd]
    unfold Aux.Q Aux.K q delta Data.q
    ring
  have hw : (1-p+p*Aux.Q u w-Aux.K u w)/delta = w^2 := by
    rw [div_eq_iff hd]
    unfold Aux.Q Aux.K p delta Data.p
    ring
  rw [uAbs,wAbs,kAt_eq hk he,sub_neg_eq_add,← sub_eq_add_neg,hu,hw,
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  exact ⟨rfl,rfl⟩

theorem uD_cont (F : ℝ) (hx : 0 < x) : ContinuousAt (uD F) x := by
  have hd := ChordForm.delta_pos
  unfold uD H₂ ChordForm.H uAbs kAt
  fun_prop (disch := positivity)

theorem wD_cont (F : ℝ) (hx : 0 < x) : ContinuousAt (wD F) x := by
  have hd := ChordForm.delta_pos
  unfold wD H₁ ChordForm.H wAbs kAt
  fun_prop (disch := positivity)

private theorem pos_int {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable f volume x y :=
  ContinuousOn.intervalIntegrable (fun _ hs => (hc ((lt_min hx hy).trans_le hs.1)).continuousWithinAt)

def prim (f : ℝ → ℝ) (z : ℝ) := ∫ s in 1..z, f s

private theorem prim_der {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) : HasDerivAt (prim f) (f x) x := by
  have h : ContinuousOn f (Ioi 0) := fun _ hs => (hc hs).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (pos_int hc zero_lt_one hx)
    ⟨Ioi 0,Ioi_mem_nhds hx,h.aestronglyMeasurable measurableSet_Ioi⟩ (hc hx)

theorem prim_diff {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) (hy : 0 < y) : (∫ s in x..y, f s) = prim f y - prim f x := by
  have h := intervalIntegral.integral_add_adjacent_intervals (pos_int hc zero_lt_one hx)
    (pos_int hc hx hy)
  unfold prim
  linarith only [h]

namespace Curve
variable (P : Curve)

def pot (F a b s : ℝ) := a*prim (uD F) (P.z s) - b*prim (wD F) (P.z s) - base (P.u s) (P.w s)

structure Part (F a b s : ℝ) : Prop where
  level : height (P.u s) (P.w s) = F
  usign : a*|P.u s| = P.u s
  wsign : b*|P.w s| = P.w s

theorem arc {i j a b : ℝ} (hij : i ≤ j) (h : ∀ s ∈ Icc i j, P.Part F a b s) :
    (∫ s in i..j, -P.pull s) = P.pot F a b j - P.pot F a b i := by
  have hd (s : ℝ) := (P.u_smooth s).differentiableAt_one.hasDerivAt
  have he (s : ℝ) := (P.w_smooth s).differentiableAt_one.hasDerivAt
  have hz (s : ℝ) := ChordForm.Q_deriv (hd s) (he s)
  have hp (s : ℝ) := ChordForm.primitive_deriv (P.x s) (hd s) (he s) (P.pos s).1.ne' (P.pos s).2.ne
  have ht (s : ℝ) := (hasDerivAt_const s ((Data.g:ℝ)*Chart.m)).div (hz s) (P.pos s).1.ne'
  have hU (s : ℝ) := ((prim_der (uD_cont F) (P.pos s).1).comp s (hz s)).const_mul a
  have hW (s : ℝ) := ((prim_der (wD_cont F) (P.pos s).1).comp s (hz s)).const_mul b
  have hD (s : ℝ) := ((hU s).sub (hW s)).sub ((hp s).sub (ht s))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hij
    (fun s _ => (hD s).continuousAt.continuousWithinAt) _ (P.pull_cont.neg.intervalIntegrable _ _)
  intro s hs
  have hm := h s (Ioo_subset_Icc_self hs)
  have hk := (P.pos s).2
  have hn : ∀ᶠ t in 𝓝 s, height (P.u t) (P.w t) = F :=
    Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) (fun t ht => (h t ht).level)
  have hf := (ChordForm.height_deriv (hd s) (he s) (P.pos s).1.ne' hk.ne).unique
    ((hasDerivAt_const s F).congr_of_eventuallyEq hn)
  obtain ⟨hu,hw⟩ := axis_eq hk hm.level
  apply (hD s).congr_deriv
  rw [hf,uD,wD,hu,hw,kAt_eq hk hm.level,ChordForm.dzCoeff]
  unfold pull
  field_simp [(P.pos s).1.ne',hk.ne]
  linear_combination -H₂ (Aux.Q (P.u s) (P.w s)) *
    Aux.dQ (P.u s) (P.w s) (deriv P.u s) (deriv P.w s) * hm.usign +
    H₁ (Aux.Q (P.u s) (P.w s)) *
    Aux.dQ (P.u s) (P.w s) (deriv P.u s) (deriv P.w s) * hm.wsign

end Curve
end
end Peak77.Nominal

/-! # The two peak contours and their U turning points -/
namespace Peak77.Nominal
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (height)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi

structure Graph (j : Bool) (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  closed : r (2*π) = r 0
  tile' : ∀ s, tile j (V s (r s)) (X j false s (r s))
  level : ∀ s, A j false s (r s) = h

namespace Graph
variable {j : Bool} {h s : ℝ} (D : Graph j h)

def v (s : ℝ) := V s (D.r s)
def y (s : ℝ) := Y s (D.r s)
def u (s : ℝ) := X j false s (D.r s)
def w (s : ℝ) := W j (D.v s) (D.u s)
def x (s : ℝ) := c*D.u s+e*D.w s
theorem tile_at (s : ℝ) : tile j (D.v s) (D.u s) := D.tile' s

theorem v_gt (s : ℝ) : u0 < D.v s :=
  (show u0 < vmin by linarith only [u0_bounds.2,vmin_bounds.1]).trans (D.tile_at s).1

theorem v_smooth (s : ℝ) : ContDiffAt ℝ 1 D.v s :=
  contDiffAt_const.add ((D.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 D.y s :=
  contDiffAt_const.add ((D.smooth s).mul Real.contDiff_sin.contDiffAt)
theorem y_cont : Continuous D.y := continuous_iff_continuousAt.mpr (fun s => (D.y_smooth s).continuousAt)
theorem u_smooth (s : ℝ) : ContDiffAt ℝ 1 D.u s :=
  ((Polar.U_smooth j false).of_le (by norm_num)).contDiffAt.comp
    (f:=fun t => (D.v t,D.y t)) s ((D.v_smooth s).prodMk (D.y_smooth s))
theorem w_smooth (s : ℝ) : ContDiffAt ℝ 1 D.w s :=
  ((Coords.W_smooth (D.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (D.v t,D.u t)) s ((D.v_smooth s).prodMk (D.u_smooth s))

theorem qeq (s : ℝ) : Aux.Q (D.u s) (D.w s) = Z (D.v s) (D.u s) := Coords.Qid (D.tile_at s)
theorem keq (s : ℝ) : Aux.K (D.u s) (D.w s) = -k (D.v s) := Coords.Kid (D.tile_at s)
theorem pos (s : ℝ) : 0 < Aux.Q (D.u s) (D.w s) ∧ Aux.K (D.u s) (D.w s) < 0 := by
  rw [D.qeq,D.keq,neg_lt_zero]
  exact ⟨lt_of_lt_of_le (by norm_num) (Coords.Z_lower (D.tile_at s)),
    (one_div_pos.mpr G_pos).trans_le (D.tile_at s).2.1⟩

def curve : Curve where
  x := D.x
  u := D.u
  w := D.w
  x_smooth s := (contDiffAt_const.mul (D.u_smooth s)).add (contDiffAt_const.mul (D.w_smooth s))
  u_smooth := D.u_smooth
  w_smooth := D.w_smooth
  pos := D.pos

theorem energy (s : ℝ) :
    height (D.u s) (D.w s) = F0-h+depth j false (D.y s) := by
  have he : B j false (D.v s) (D.u s) + depth j false (D.y s) = h := D.level s
  have hb : Energy.raw j false (D.v s) (D.u s) = B j false (D.v s) (D.u s) :=
    (Energy.unclip (b:=false) (D.tile_at s)).self_of_nhds
  rw [← hb,Energy.raw,K,show ep false=0 from rfl,zero_mul,sub_zero,zero_mul,sub_zero] at he
  rw [height,D.qeq,D.keq,Real.log_neg_eq_log,div_eq_mul_inv]
  linarith only [he]

theorem end_eq : D.u (2*π) = D.u 0 ∧ D.w (2*π) = D.w 0 := by
  have hv : D.v (2*π) = D.v 0 := by simp only [v,V,D.closed,Real.cos_two_pi,Real.cos_zero]
  have hy : D.y (2*π) = D.y 0 := by simp only [y,Y,D.closed,Real.sin_two_pi,Real.sin_zero]
  have hu : D.u (2*π) = D.u 0 := by
    change U j false (D.v _) (D.y _) = U j false (D.v _) (D.y _)
    rw [hv,hy]
  exact ⟨hu,by rw [w,w,hv,hu]⟩

theorem y_one (hs : Real.sin s = 0) : D.y s = 1 := by rw [y,Y,hs,mul_zero,add_zero]
theorem u_zero (hs : Real.sin s = 0) : D.u s = 0 := by
  change U j false (D.v s) (D.y s) = _
  rw [D.y_one hs]
  cases j <;> norm_num [U,z,stretch_nominal]

theorem height_eq (hs : j = true ∨ 0 ≤ D.y s) : height (D.u s) (D.w s) = F0-h := by
  rw [D.energy]
  cases j
  · have hy : 0 ≤ D.y s := hs.resolve_left Bool.false_ne_true
    simp only [depth,Bool.false_eq_true,if_false,stretch_nominal,max_eq_left hy,
      show ep false = 0 from rfl,zero_mul,add_zero,sub_self]
  · simp only [depth,if_true,add_zero]

theorem wsign (s : ℝ) : sgn j * |D.w s| = D.w s := by
  rw [w,Coords.W_abs]
  rfl

private theorem turn (hs : Real.sin s = 0) :
    q*(1-D.curve.z s)-1 = kAt (F0-h) (D.curve.z s) := by
  have he := D.height_eq (s:=s) (Or.inr (by rw [D.y_one hs]; norm_num))
  change q*(1-Aux.Q (D.u s) (D.w s))-1 = kAt (F0-h) (Aux.Q (D.u s) (D.w s))
  rw [kAt_eq (D.pos s).2 he,D.u_zero hs,Aux.K,Aux.Q,q,Data.q]
  ring

theorem turns : Turns (F0-h) (D.curve.z 0) (D.curve.z π) := by
  refine ⟨(D.pos 0).1,?_,D.turn Real.sin_zero,D.turn Real.sin_pi⟩
  change Aux.Q (D.u 0) (D.w 0) < Aux.Q (D.u π) (D.w π)
  rw [D.qeq,D.qeq,D.u_zero Real.sin_zero,D.u_zero Real.sin_pi,Z,Z]
  have hv : D.v π < D.v 0 := by
    rw [v,v,V,V,Real.cos_pi,Real.cos_zero]
    linarith only [D.positive 0,D.positive π]
  have hv' : 0 < D.v π := by linarith only [(D.tile_at π).1,vmin_bounds.1]
  have hk : k (D.v π) < k (D.v 0) := sub_lt_sub_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hv'.le (by decide : (2:ℕ) ≠ 0)) Coords.a_pos) _
  exact sub_lt_sub_right (sub_lt_sub_left
    (div_lt_div_of_pos_right (add_lt_add_right hk 1) Coords.q_pos) 1) _

theorem first_y (hs : s ∈ Icc 0 π) : 1 ≤ D.y s :=
  le_add_of_nonneg_right (mul_nonneg (D.positive s).le (Real.sin_nonneg_of_mem_Icc hs))
theorem last_y (hs : s ∈ Icc π (2*π)) : D.y s ≤ 1 := by
  have he : Real.sin s = -Real.sin (s-π) := by rw [← Real.sin_add_pi,sub_add_cancel]
  have ht : s-π ∈ Icc 0 π := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hn : Real.sin s ≤ 0 := by rw [he]; exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ht)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (D.positive s).le hn)

end Graph
end
end Peak77.Nominal

/-! # Quadrants of the level arcs and the collapsed part of the lower chart -/
namespace Peak77.Nominal.Graph
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW height)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {h s : ℝ}

theorem first_up (D : Graph true h) (hs : s ∈ Icc 0 π) : D.curve.Part (F0-h) (-1) 1 s := by
  have hu : D.u s ≤ 0 := sub_nonpos.mpr (D.first_y hs)
  exact ⟨D.height_eq (Or.inl rfl),by change -1*|D.u s| = D.u s;rw [abs_of_nonpos hu];ring,D.wsign s⟩

theorem last_up (D : Graph true h) (hs : s ∈ Icc π (2*π)) : D.curve.Part (F0-h) 1 1 s := by
  have hu : 0 ≤ D.u s := sub_nonneg.mpr (D.last_y hs)
  exact ⟨D.height_eq (Or.inl rfl),by change 1*|D.u s| = D.u s;rw [abs_of_nonneg hu,one_mul],D.wsign s⟩

variable (D : Graph false h)

theorem formula (s : ℝ) : D.u s = (D.v s-u0)*((max (D.y s) 0)^3-1) := by
  change (D.v s-u0)*(z false (D.y s)-1) = _
  rw [z,stretch_nominal,stretch_nominal,max_eq_left zero_le_one,one_pow,div_one]

theorem first_down (hs : s ∈ Icc 0 π) : D.curve.Part (F0-h) 1 (-1) s := by
  have hp := D.first_y hs
  have hu : 0 ≤ D.u s := by
    rw [D.formula,max_eq_left (zero_le_one.trans hp)]
    exact mul_nonneg (sub_nonneg.mpr (D.v_gt s).le) (sub_nonneg.mpr (one_le_pow₀ hp))
  exact ⟨D.height_eq (Or.inr (zero_le_one.trans hp)),
    by change 1*|D.u s| = D.u s;rw [abs_of_nonneg hu,one_mul],D.wsign s⟩

private theorem last_bounds (hs : s ∈ Icc π (2*π)) : u0-D.v s ≤ D.u s ∧ D.u s ≤ 0 := by
  have hp : 0 ≤ max (D.y s) 0 := le_max_right _ _
  have hr : max (D.y s) 0 ≤ 1 := max_le (D.last_y hs) zero_le_one
  have ht := sub_nonneg.mpr (D.v_gt s).le
  rw [D.formula]
  exact ⟨by linarith only [mul_nonneg ht (pow_nonneg hp 3)],
    mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (pow_le_one₀ hp hr))⟩

theorem last_down (hs : s ∈ Icc π (2*π)) (hy : 0 ≤ D.y s) : D.curve.Part (F0-h) (-1) (-1) s := by
  have hu := (D.last_bounds hs).2
  exact ⟨D.height_eq (Or.inr hy),by change -1*|D.u s| = D.u s;rw [abs_of_nonpos hu];ring,D.wsign s⟩

theorem u_wall (hy : D.y s ≤ 0) : D.u s = u0-D.v s := by
  rw [D.formula,max_eq_right hy]
  ring

theorem wall (hy : D.y s ≤ 0) : D.u s = wallU (D.x s) ∧ D.w s = wallW (D.x s) := by
  have he := D.u_wall hy
  have hv := (D.tile_at s).1
  have hw : D.w s = -w0 (D.v s) := by
    rw [w,W,Coords.w_unclip (D.tile_at s),he,← Coords.wall_sq,
      Real.sqrt_sq (w0_pos hv.le).le,show sgn false = -1 from rfl,neg_one_mul]
  have hy' : (point false (D.v s) (D.u s)).2 = -d := by
    change -e*D.u s+c*D.w s = -d
    rw [he,hw,w0]
    field_simp [Coords.c_pos.ne']
    ring
  have hu := Coords.Uid false (D.v s) (D.u s)
  have hw := Coords.Wid false (D.v s) (D.u s)
  rw [hy'] at hu hw
  exact ⟨hu.symm,hw.symm⟩

theorem abscissa (hy : D.y s ≤ 0) : c*D.x s + e*d = u0 - D.v s := by
  have he := (D.wall hy).1.symm.trans (D.u_wall hy)
  change c*D.x s-e*(-d) = _ at he
  linarith only [he]

theorem contact (hy : D.y s = 0) : D.x s < 0 ∧
    (0 < Q (D.x s) ∧ Kcut (D.x s) < 0) ∧ Quartic77.Fixed.Dyadic.Contact.height (D.x s) = F0-h := by
  have hp := D.pos s
  have hf := D.height_eq (Or.inr hy.ge)
  obtain ⟨hu,hw⟩ := D.wall hy.le
  rw [hu,hw] at hp hf
  have hd : 0 < e*d := mul_pos Coords.e_pos (lt_trans (by norm_num) d_bounds.1)
  have hc : c*D.x s < 0 := by linarith only [D.abscissa hy.le,D.v_gt s,hd]
  exact ⟨neg_of_mul_neg_right hc Coords.c_pos.le,hp,hf⟩

def mid := π + π/2

theorem mid_between : π < mid ∧ mid < 2*π := by
  unfold mid
  constructor <;> linarith only [Real.pi_pos]

theorem mid_y (hh : 0 < h) : D.y mid < 0 := by
  by_contra! hy
  have hv : D.v mid = v0 := by
    rw [v,V,mid,Real.cos_add,Real.sin_pi,Real.cos_pi_div_two]
    ring
  have hu := D.last_bounds ⟨mid_between.1.le,mid_between.2.le⟩
  rw [hv] at hu
  have he := D.height_eq (Or.inr hy)
  rw [height,D.qeq,D.keq,Real.log_neg_eq_log,hv,F0] at he
  have hr : (D.u mid)^2 ≤ l^2 := by
    have hl : -l ≤ D.u mid := by unfold l; linarith only [hu.1]
    nlinarith only [hl,hu.2]
  have hk : Z v0 l ≤ Z v0 (D.u mid) := by
    unfold Z
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hr
      (le_trans (by norm_num) pq_bounds.1.le)) _
  linarith only [he,hh,Real.log_le_log (lt_trans (by norm_num) Zref_bounds.1) hk]

end
end Peak77.Nominal.Graph

/-! # The cut is met at exactly two angles of the lower peak -/
namespace Peak77.Nominal.Graph
open Set
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {h s t : ℝ}

private theorem root {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0) :
    ∃ s ∈ Ioo i j, f s = 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hij hf.continuousOn ⟨hj.le,hi.le⟩
  refine ⟨s,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne hs.1 (fun e => hi.ne' (e ▸ he))
  · exact lt_of_le_of_ne hs.2 (fun e => hj.ne (e ▸ he))

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0)
    (hu : ∀ s ∈ Ioo i j, ∀ t ∈ Ioo i j, f s = 0 → f t = 0 → s = t) :
    ∃ q ∈ Ioo i j, f q = 0 ∧ (∀ s ∈ Icc i q, 0 ≤ f s) ∧
      ∀ s ∈ Icc q j, f s ≤ 0 := by
  obtain ⟨q,hq,he⟩ := root hf hij hi hj
  refine ⟨q,hq,he,?_,?_⟩
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.1 hi hn
    have hlt := ht.2.trans_le hs.2
    exact hlt.ne (hu t ⟨ht.1,hlt.trans hq.2⟩ q hq het he)
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.2 hn hj
    have hlt := hs.1.trans_lt ht.1
    exact hlt.ne (hu q hq t ⟨hq.1.trans hlt,ht.2⟩ he het)

private theorem cos_mono : StrictMonoOn Real.cos (Icc π (2*π)) := by
  intro x hx y hy hxy
  have hh (x : ℝ) (hx : x ∈ Icc π (2*π)) : x-π ∈ Icc 0 π :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hp := Real.strictAntiOn_cos (hh x hx) (hh y hy) (sub_lt_sub_right hxy π)
  rwa [Real.cos_sub_pi,Real.cos_sub_pi,neg_lt_neg_iff] at hp

private theorem cos_mid : Real.cos mid = 0 := by
  rw [mid,Real.cos_add,Real.sin_pi,Real.cos_pi_div_two]
  ring

variable (D : Graph false h)

private theorem hit_eq (hs : s ∈ Icc π (2*π)) (ht : t ∈ Icc π (2*π))
    (hy : D.y s = 0) (hy' : D.y t = 0) (hx : D.x s = D.x t) : s = t := by
  have hv : D.v s = D.v t := by
    have h₁ := D.abscissa hy.le
    rw [hx] at h₁
    linarith only [h₁,D.abscissa hy'.le]
  have hf (r : ℝ) : (D.v r-v0)^2+(D.y r-1)^2 = (D.r r)^2 := by
    unfold v y V Y
    linear_combination (D.r r)^2 * Real.sin_sq_add_cos_sq r
  have he : (D.r s)^2 = (D.r t)^2 := by rw [← hf,← hf,hv,hy,hy']
  have hrr : D.r s = D.r t := by nlinarith only [he,D.positive s,D.positive t]
  unfold v V at hv
  rw [hrr] at hv
  exact cos_mono.injOn hs ht (mul_left_cancel₀ (D.positive t).ne' (add_left_cancel hv))

private theorem before {s : ℝ} (hs : s ∈ Ioo π mid) : s ∈ Icc π (2*π) :=
  ⟨hs.1.le,(hs.2.trans mid_between.2).le⟩
private theorem after {s : ℝ} (hs : s ∈ Ioo mid (2*π)) : s ∈ Icc π (2*π) :=
  ⟨(mid_between.1.trans hs.1).le,hs.2.le⟩

private theorem hits (hs : s ∈ Ioo π mid) (ht : t ∈ Ioo mid (2*π))
    (hy : D.y s = 0) (hy' : D.y t = 0) : Contacts (F0-h) (D.x t) (D.x s) := by
  have hmid : mid ∈ Icc π (2*π) := ⟨mid_between.1.le,mid_between.2.le⟩
  have h₁ := cos_mono (before hs) hmid hs.2
  have h₂ := cos_mono hmid (after ht) ht.1
  rw [cos_mid] at h₁ h₂
  have hv : D.v s < D.v t := by
    unfold v V
    linarith only [mul_neg_of_pos_of_neg (D.positive s) h₁,mul_pos (D.positive t) h₂]
  have he : D.x t < D.x s := by
    apply lt_of_mul_lt_mul_left _ Coords.c_pos.le
    linarith only [D.abscissa hy.le,D.abscissa hy'.le,hv]
  obtain ⟨hs',hu,he'⟩ := D.contact hy
  obtain ⟨_,hw,hf⟩ := D.contact hy'
  exact ⟨he,hs',hw,hu,hf,he'⟩

structure Slices (s t : ℝ) : Prop where
  first : π < s
  middle : s < t
  last : t < 2*π
  contacts : Contacts (F0-h) (D.x t) (D.x s)
  first_arc : ∀ x ∈ Icc π s, 0 ≤ D.y x
  wall : ∀ x ∈ Icc s t, D.y x ≤ 0
  last_arc : ∀ x ∈ Icc t (2*π), 0 ≤ D.y x

theorem slices (hh : 0 < h) : ∃ s t, D.Slices s t := by
  have ha : 0 < D.y π := by rw [D.y_one Real.sin_pi]; exact zero_lt_one
  have hb := D.mid_y hh
  have hc : 0 < D.y (2*π) := by rw [D.y_one Real.sin_two_pi]; exact zero_lt_one
  obtain ⟨a,ha',he⟩ := root D.y_cont mid_between.1.le ha hb
  obtain ⟨b,hb',hf⟩ := root (f:=fun x => -D.y x) D.y_cont.neg mid_between.2.le
    (neg_pos.mpr hb) (neg_neg_of_pos hc)
  rw [neg_eq_zero] at hf
  have noMore {x : ℝ} (hx : x ∈ Icc π (2*π)) (hy : D.y x = 0) : x = a ∨ x = b := by
    obtain ⟨hn,hp,ht⟩ := D.contact hy
    rcases (D.hits ha' hb' he hf).root hn hp ht with ht | ht
    · exact Or.inr (D.hit_eq hx (after hb') hy hf ht)
    · exact Or.inl (D.hit_eq hx (before ha') hy he ht)
  have uniq₁ {s : ℝ} (hs : s ∈ Ioo π mid) (hy : D.y s = 0) : s = a :=
    (noMore (before hs) hy).resolve_right (hs.2.trans hb'.1).ne
  have uniq₂ {s : ℝ} (hs : s ∈ Ioo mid (2*π)) (hy : -D.y s = 0) : s = b :=
    (noMore (after hs) (neg_eq_zero.mp hy)).resolve_left (ha'.2.trans hs.1).ne'
  obtain ⟨s,hs,hs',hp,hq⟩ := crossing D.y_cont mid_between.1.le ha hb
    (fun _ ht _ ht' he hf => (uniq₁ ht he).trans (uniq₁ ht' hf).symm)
  obtain ⟨t,ht,ht',hr,hl⟩ := crossing (f:=fun x => -D.y x) D.y_cont.neg mid_between.2.le
    (neg_pos.mpr hb) (neg_neg_of_pos hc)
    (fun _ ht _ ht' he hf => (uniq₂ ht he).trans (uniq₂ ht' hf).symm)
  refine ⟨s,t,hs.1,hs.2.trans ht.1,ht.2,D.hits hs ht hs' (neg_eq_zero.mp ht'),hp,?_,?_⟩
  · intro x hx
    rcases le_total x mid with h | h
    · exact hq x ⟨hx.1,h⟩
    · exact neg_nonneg.mp (hr x ⟨h,hx.2⟩)
  · exact fun x hx => neg_nonpos.mp (hl x hx)

end
end Peak77.Nominal.Graph

/-! # Signed contour formulas for the two peak charts -/
namespace Peak77.Nominal
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {s t h : ℝ}

private theorem Curve.split (P : Curve) (x y z : ℝ) :
    (∫ s in x..z, -P.pull s) = (∫ s in x..y, -P.pull s) + (∫ s in y..z, -P.pull s) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (P.pull_cont.neg.intervalIntegrable x y) (P.pull_cont.neg.intervalIntegrable y z)).symm

namespace Graph

private theorem end_pot {j : Bool} (D : Graph j h) (F a b : ℝ) :
    D.curve.pot F a b (2*π) = D.curve.pot F a b 0 := by
  unfold Curve.pot Curve.z
  change a*prim (uD F) (Aux.Q (D.u _) (D.w _)) -
    b*prim (wD F) (Aux.Q (D.u _) (D.w _)) - base (D.u _) (D.w _) = _
  rw [D.end_eq.1,D.end_eq.2]
  rfl

theorem upper_integral (D : Graph true h) :
    (∫ s in 0..2*π, -D.curve.pull s) = test true h := by
  have ha := D.curve.arc Real.pi_pos.le (fun t ht => D.first_up ht)
  have hb := D.curve.arc (show π ≤ 2*π by linarith only [Real.pi_pos]) (fun t ht => D.last_up ht)
  rw [D.curve.split 0 π (2*π),ha,hb,D.end_pot]
  change _ = upper (F0-h) (Nominal.turns (F0-h)).1 (Nominal.turns (F0-h)).2
  rw [D.turns.eq]
  change _ = -2*(∫ z in D.curve.z 0..D.curve.z π, uD (F0-h) z)
  rw [prim_diff (uD_cont _) (show 0 < D.curve.z 0 from (D.pos _).1)
    (show 0 < D.curve.z π from (D.pos _).1)]
  unfold Curve.pot
  ring

private theorem wall_pot (D : Graph false h) (F a b : ℝ) (hs : D.y s ≤ 0) :
    D.curve.pot F a b s =
      a*prim (uD F) (Q (D.x s)) - b*prim (wD F) (Q (D.x s)) - wallBase (D.x s) := by
  unfold Curve.pot Curve.z
  change a*prim (uD F) (Aux.Q (D.u s) (D.w s)) -
    b*prim (wD F) (Aux.Q (D.u s) (D.w s)) - base (D.u s) (D.w s) = _
  rw [(D.wall hs).1,(D.wall hs).2]
  rfl

theorem lower_integral (D : Graph false h) (hh : 0 < h) :
    (∫ i in 0..2*π, -D.curve.pull i) = test false h := by
  obtain ⟨s,t,m⟩ := D.slices hh
  have ha := D.curve.arc Real.pi_pos.le (fun i hi => D.first_down hi)
  have hb := D.curve.arc m.first.le (fun i hi => D.last_down
    ⟨hi.1,hi.2.trans (m.middle.trans m.last).le⟩ (m.first_arc i hi))
  have hc := D.curve.arc m.last.le (fun i hi => D.last_down
    ⟨(m.first.trans m.middle).le.trans hi.1,hi.2⟩ (m.last_arc i hi))
  have hd : (∫ i in s..t, -D.curve.pull i) =
      ∫ x in D.x t..D.x s, Quartic77.Fixed.Dyadic.ChordForm.wallPsi x := by
    rw [intervalIntegral.integral_neg,D.curve.wall m.middle.le (fun i hi => D.wall (m.wall i hi)),
      intervalIntegral.integral_symm,neg_neg]
    rfl
  rw [D.curve.split 0 π (2*π),D.curve.split π s (2*π),D.curve.split s t (2*π),
    ha,hb,hc,hd,D.end_pot,D.wall_pot _ _ _ (m.wall s ⟨le_rfl,m.middle.le⟩),
    D.wall_pot _ _ _ (m.wall t ⟨m.middle.le,le_rfl⟩)]
  change _ = lower (F0-h) (Nominal.turns (F0-h)).1 (Nominal.turns (F0-h)).2
    (contacts (F0-h)).1 (contacts (F0-h)).2
  rw [D.turns.eq,m.contacts.eq]
  have h₁ : 0 < D.curve.z 0 := (D.pos _).1
  have h₂ : 0 < D.curve.z π := (D.pos _).1
  have h₃ := m.contacts.left.1
  have h₄ := m.contacts.right.1
  change _ = lower (F0-h) (D.curve.z 0) (D.curve.z π) (D.x t) (D.x s)
  rw [lower,prim_diff (uD_cont _) h₁ h₂,prim_diff (uD_cont _) h₄ h₂,
    prim_diff (uD_cont _) h₁ h₃,prim_diff (wD_cont _) h₃ h₄]
  unfold Curve.pot
  ring

theorem integral {j : Bool} (D : Graph j h) (hh : 0 < h) :
    (∫ s in 0..2*π, -D.curve.pull s) = test j h := by
  cases j
  · exact D.lower_integral hh
  · exact D.upper_integral

end Graph
end
end Peak77.Nominal

/-! # Equality between the angular displacement test and the two peak contours -/

namespace Peak77.Nominal
open Quartic77.Fixed Set Filter
open Quartic77.Fixed.Dyadic.ChordForm (psi)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ}

private theorem theta_pull (v u α β : ℝ) :
    theta false (point j v u).1 (point j v u).2 (c*α+e*β) (-e*α+c*β) =
      psi (point j v u).1 u (W j v u) α β := by
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  have h₁ : Aux.U (c*α+e*β) (-e*α+c*β) = α := by
    change c*(c*α+e*β)-e*(-e*α+c*β)=α
    linear_combination α*hr
  have h₂ : Aux.W (c*α+e*β) (-e*α+c*β) = β := by
    change e*(c*α+e*β)+c*(-e*α+c*β)=β
    linear_combination β*hr
  simp only [theta,Bool.false_eq_true,if_false,Coords.Uid,Coords.Wid,h₁,h₂]

private theorem pull (v u α β : ℝ) :
    psi (point j v u).1 u (W j v u) β (Wv j v u*α+Wu j v u*β) =
      P j false v u*α + T j false v u*β := by
  have hp := theta_pull (j:=j) v u 0 (Wv j v u)
  have ht := theta_pull (j:=j) v u 1 (Wu j v u)
  simp only [mul_zero,zero_add,mul_one] at hp ht
  rw [P,T,hp,ht]
  have he := Cap77.psi_linear (point j v u).1 u (W j v u) 0 (Wv j v u) 1 (Wu j v u) α β
  simpa only [mul_zero,mul_one,zero_add,mul_comm] using he

theorem Graph.pull_eq (D : Graph j h) (s : ℝ) :
    D.curve.pull s = rad j false s (D.r s)*deriv D.r s + ang j false s (D.r s) := by
  have hr := (D.smooth s).differentiableAt_one.hasDerivAt
  have hv : HasDerivAt D.v (-D.r s*Real.sin s+Real.cos s*deriv D.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_cos s)).const_add v0).congr_deriv
    ring
  have hy : HasDerivAt D.y (D.r s*Real.cos s+Real.sin s*deriv D.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_sin s)).const_add 1).congr_deriv
    ring
  have hu : HasDerivAt D.u (Xs j false s (D.r s)+Xr j false s (D.r s)*deriv D.r s) s := by
    apply (Polar.U_der j false hv hy).congr_deriv
    unfold Xs Xr Graph.v Graph.y
    ring
  have hw : HasDerivAt D.w
      (Wv j (D.v s) (D.u s)*deriv D.v s+Wu j (D.v s) (D.u s)*deriv D.u s) s :=
    along ((Coords.W_smooth (D.tile_at s)).differentiableAt (by norm_num))
      hv.differentiableAt.hasDerivAt hu.differentiableAt.hasDerivAt
  change psi (point j (D.v s) (D.u s)).1 (D.u s) (W j (D.v s) (D.u s))
    (deriv D.u s) (deriv D.w s) = _
  rw [hw.deriv,pull,hv.deriv,hu.deriv]
  unfold rad ang Graph.v Graph.u
  ring

def graph (hh : h ∈ Scalar.strip j) : Graph j h where
  r s := R j false s h
  smooth s := (R_smooth (j:=j) (b:=false) (s:=s) hh).comp
    (f:=fun t => (t,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem hh).1
  closed := by simpa only [zero_add] using R_period (j:=j) (b:=false) (s:=0) hh
  tile' _ := R_tile hh
  level _ := A_R hh

theorem turns_spec (hh : h ∈ Scalar.strip j) :
    Turns (F0-h) (turns (F0-h)).1 (turns (F0-h)).2 := by
  have ht := (graph hh).turns
  rw [ht.eq]
  exact ht

theorem contacts_spec (hh : h ∈ Scalar.strip false) :
    Contacts (F0-h) (contacts (F0-h)).1 (contacts (F0-h)).2 := by
  obtain ⟨s,t,ht⟩ := (graph hh).slices (lt_trans (by norm_num) hh.1)
  rw [ht.contacts.eq]
  exact ht.contacts

private theorem H_curve (hh : h ∈ Scalar.strip j) (s : ℝ) :
    H j false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  rfl

theorem period (hh : h ∈ Scalar.strip j) : (∫ s in 0..2*π, H j false s h) = test j h := by
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).integral (lt_trans (by norm_num) hh.1)

theorem slope (hh : h ∈ Scalar.strip j) :
    deriv (fun t => ∫ s in 0..2*π, H j false s t) h = deriv (test j) h := by
  have he : (fun t => ∫ s in 0..2*π, H j false s t) =ᶠ[𝓝 h] test j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => period hx)
  exact he.deriv_eq

end
end Peak77.Nominal
