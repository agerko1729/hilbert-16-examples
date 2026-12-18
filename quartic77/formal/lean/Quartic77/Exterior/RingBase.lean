import Quartic77.Exterior.PeakNominal
import Quartic77.Exterior.Wall
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse

/- Adapted from Quartic75.Exterior ARData, ARContactSign, ARContact, ARAxisBase, ARAxis, ARRoot, ARCut. -/

/-! # Period data for the two annular components -/

namespace Ring77
open Quartic77.Fixed
export Peak77.Nominal (kAt kAt_pos kAt_eq)
export Low77 (Q K C d X H P B weight core E0 ref)
noncomputable section
set_option autoImplicit false

def Edge (inner : Bool) (z k : ℝ) : Prop :=
  if inner then 6/1000 < z ∧ k < 1/10^30 else z < 6/1000 ∧ 6/1000 < k

structure Hit (inner right : Bool) (F t : ℝ) : Prop where
  side : if right then 0 < t else t < 0
  pos : 0 < Q t
  neg : K t < 0
  level : Quartic77.Fixed.Dyadic.Contact.height t = F
  edge : Edge inner (Q t) (-K t)

def x (inner right : Bool) (F : ℝ) := Classical.epsilon (Hit inner right F)

structure Root (inner i : Bool) (F s z : ℝ) : Prop where
  pos : 0 < z
  eqn : C i*z+kAt F z = C i-1+d i*s^2
  sign : if inner then 0 < C i*z-Chart.m*kAt F z else C i*z-Chart.m*kAt F z < 0

def Z (inner i : Bool) (F s : ℝ) := Classical.epsilon (Root inner i F s)
def k (inner i : Bool) (F s : ℝ) := kAt F (Z inner i F s)
def interval (inner i : Bool) (F : ℝ) := Set.Icc (X i (x inner false F)) (X i (x inner true F))
def band : Set ℝ := Set.Ioo (-30) (-554/100)

def cut := Low77.Fractions.primitive
def diff (inner : Bool) (v : ℝ → ℝ) (F : ℝ) := v (x inner true F) - v (x inner false F)
def axisMass (inner : Bool) (g : Bool → ℝ → ℝ → ℝ) (i : Bool) (F : ℝ) :=
  ∫ s in X i (x inner false F)..X i (x inner true F), g i F s
def mass (inner : Bool) (g : Bool → ℝ → ℝ → ℝ) (F : ℝ) :=
  axisMass inner g true F - axisMass inner g false F

def A (inner i : Bool) (F s : ℝ) := H i (Z inner i F s) /
  (Z inner i F s*(C i*Z inner i F s-Chart.m*k inner i F s))
def D (i : Bool) (F s : ℝ) := (P i (B i s)-P i (Z true i F s))/weight F
def outer (i : Bool) (F s : ℝ) := P i (Z false i F s)/weight F
def shift (j : Bool) (F : ℝ) := (E0 (EllipseRef77.epX j)-E0 (x true j F))/weight F

def E (inner : Bool) (F : ℝ) := diff inner (fun t => (Q t)^(Chart.m-1:ℝ)*core t) F +
  mass inner (fun i f s => P i (Z inner i f s)) F
def piece (inner : Bool) (F : ℝ) := diff inner cut F - E inner F / weight F
def test (F : ℝ) := piece true F - piece false F

end
end Ring77

namespace Annular77.Nominal

noncomputable def test (j : Bool) (h : ℝ) := if j then Ring77.test (-h) else -Ring77.test (-h)

end Annular77.Nominal

/-! # Location of the four annular contacts and the transverse slope -/
namespace Ring77
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open Low77 (epX ep_left ep_right K_split Q_eq Q' K' slope)
open Low77 (a_range b_range)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F s : ℝ}

theorem Hit.left (h : Hit b false F s) : s < epX false := by
  have hz : s < 0 := h.side
  have hp : 0 < epX true-s := by linarith only [hz,ep_right.1]
  by_contra! hn
  have hk := h.neg
  rw [K_split] at hk
  exact hk.not_ge (mul_nonneg (mul_nonneg Contact.a_pos.le (sub_nonneg.mpr hn)) hp.le)

theorem Hit.right (h : Hit b true F s) : epX true < s := by
  have hz : 0 < s := h.side
  have hp : 0 < s-epX false := by linarith only [hz,ep_left.2]
  by_contra! hn
  have hk := h.neg
  rw [K_split] at hk
  exact hk.not_ge (mul_nonneg (mul_pos Contact.a_pos hp).le (sub_nonneg.mpr hn))

theorem Hit.inner_dist (h : Hit true j F s) : |s-epX j| ≤ 1/10^30 := by
  have he : -K s < 1/10^30 := h.edge.2
  rw [K_split] at he
  cases j
  · have hx := h.left
    have hp : 1 ≤ Contact.a*(epX true-s) := by
      nlinarith only [ep_left.2,ep_right.1,a_range.1,hx]
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith only [he,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx.le)]
  · have hx := h.right
    have hp : 1 ≤ Contact.a*(s-epX false) := by
      nlinarith only [ep_left.2,ep_right.1,a_range.1,hx]
    rw [abs_of_pos (sub_pos.mpr hx)]
    linarith only [he,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx.le)]

theorem Hit.size (h : Hit b j F s) : |s| < 1 := by
  have he := h.pos
  rw [Q_eq] at he
  rw [abs_lt]
  constructor <;> nlinarith only [he,sq_nonneg (Data.d:ℝ)]

theorem Hit.outer_size (h : Hit false j F s) : 95/100 < |s| := by
  have he : Q s < 6/1000 := h.edge.1
  rw [Q_eq,← sq_abs s] at he
  nlinarith only [he,Chart.d_bounds.1,Chart.d_bounds.2,abs_nonneg s]

theorem Hit.outer_dist (h : Hit false j F s) :
    |s-(if j then Low77.Fractions.root else -Low77.Fractions.root)| ≤ Q s := by
  let R := Low77.Fractions.root
  have hr : 0 < R := Low77.Fractions.root_pos
  have he : Q s = R^2 - |s|^2 := by
    rw [sq_abs,show R^2 = _ from Low77.Fractions.root_sq,Low77.Fractions.Qpoly]
  have hb := h.outer_size
  have hv : |s| < R := by nlinarith only [he,h.pos,hr,hb]
  have hd : R-|s| ≤ Q s := by
    have hk := le_mul_of_one_le_right (sub_nonneg.mpr hv.le)
      (show 1 ≤ R+|s| by linarith only [hv,hb])
    nlinarith only [he,hk]
  cases j
  · have hs : s < 0 := h.side
    rw [abs_of_neg hs] at hv hd
    change |s-(-R)| ≤ _
    rw [abs_of_pos (by linarith only [hv])]
    linarith only [hd]
  · have hs : 0 < s := h.side
    rw [abs_of_pos hs] at hv hd
    change |s-R| ≤ _
    rw [abs_of_neg (sub_neg.mpr hv),neg_sub]
    exact hd

theorem Hit.k_prime (h : Hit b j F s) : 2 ≤ |K' s| ∧ |K' s| ≤ 10 := by
  have hx := abs_lt.mp h.size
  unfold K'
  have ha := mul_lt_mul_of_pos_left hx.1 Contact.a_pos
  have hb := mul_lt_mul_of_pos_left hx.2 Contact.a_pos
  constructor
  · cases j
    · have hu : s ≤ -(1/10) := by linarith only [ep_left.2,h.left]
      linarith only [mul_le_mul_of_nonneg_left hu Contact.a_pos.le,a_range.1,b_range.1,le_abs_self (2*(Contact.b-Contact.a*s))]
    · have hu : 9/10 ≤ s := by linarith only [ep_right.1,h.right]
      linarith only [mul_le_mul_of_nonneg_left hu Contact.a_pos.le,b_range.2,a_range.1,
        neg_le_abs (2*(Contact.b-Contact.a*s))]
  · rw [abs_le]
    constructor <;> linarith only [ha,hb,a_range.2,b_range.1,b_range.2]

theorem Hit.slope_ne (h : Hit b j F s) : slope s ≠ 0 := by
  have he : |Q' s| = 2*|s| := by rw [Q',abs_mul]; norm_num
  intro hn
  unfold Low77.slope at hn
  have hu : Chart.m*Q' s*K s = -K' s*Q s :=
    (div_eq_iff h.pos.ne').mp (eq_neg_of_add_eq_zero_left hn)
  have hv := congrArg abs hu
  simp only [abs_mul,abs_neg,abs_of_pos Chart.m_pos,abs_of_pos h.pos,abs_of_neg h.neg,he] at hv
  have hp : 0 ≤ Chart.m*(2*|s|) := mul_nonneg Chart.m_pos.le (by positivity)
  cases b
  · have hl : 1 ≤ 2*|s| := by linarith only [h.outer_size]
    have h₁ := mul_le_mul Chart.m_bounds.1.le hl zero_le_one Chart.m_pos.le
    have h₂ := mul_le_mul h₁ h.edge.2.le (by norm_num) hp
    have h₃ := mul_le_mul h.k_prime.2 h.edge.1.le h.pos.le (by norm_num)
    linarith only [hv,h₂,h₃]
  · have hl : 2*|s| ≤ 2 := by linarith only [h.size]
    have h₁ := mul_le_mul Chart.m_bounds.2.le hl (by positivity) (by norm_num)
    have h₂ := mul_le_mul h₁ h.edge.2.le (neg_pos.mpr h.neg).le (by norm_num)
    have h₃ := mul_le_mul h.k_prime.1 h.edge.1.le (by norm_num) (abs_nonneg _)
    linarith only [hv,h₂,h₃]


end
end Ring77

/-! # Uniqueness and local inversion of the four wall branches -/
namespace Ring77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
open Low77 (epX Q' K' Q_eq K_eq ep_right qd kd)
open Low77 (a_range b_range)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F s t : ℝ}

private lemma kd_eq (s t : ℝ) :
    K t-K s = (t-s)*(2*Contact.b-Contact.a*(t+s)) := by rw [K_eq s,K_eq t]; ring

private lemma rising (h : s ≤ t) (ht : t ≤ 0) : Q s ≤ Q t ∧ K s ≤ K t := by
  have he : 0 ≤ 2*Contact.b-Contact.a*(t+s) := by
    linarith only [b_range.1,mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le
      (show t+s ≤ 0 by linarith only [h,ht])]
  constructor
  · rw [Q_eq,Q_eq]; nlinarith only [h,ht]
  · rw [← sub_nonneg,kd_eq]
    exact mul_nonneg (sub_nonneg.mpr h) he

private lemma falling (h : s ≤ t) (hs : epX true ≤ s) : Q t ≤ Q s ∧ K t ≤ K s := by
  have hn : 0 ≤ s := by linarith only [hs,ep_right.1]
  have he : 2*Contact.b-Contact.a*(t+s) ≤ 0 := by
    linarith only [b_range.2,a_range.1,mul_le_mul_of_nonneg_left
      (show 1 ≤ t+s by linarith only [h,hs,ep_right.1]) Contact.a_pos.le]
  constructor
  · rw [Q_eq,Q_eq]; nlinarith only [h,hn]
  · rw [← sub_nonpos,kd_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) he

private lemma between {u : ℝ} (hs : Hit b j F s) (ht : Hit b j F t) (hu : u ∈ Icc s t) :
    Hit b j (Contact.height u) u := by
  cases j
  · have hv : t < 0 := ht.side
    have h : u < 0 := hu.2.trans_lt hv
    obtain ⟨hl,hk⟩ := rising hu.1 h.le
    obtain ⟨hr,hw⟩ := rising hu.2 hv.le
    refine ⟨h,hs.pos.trans_le hl,hw.trans_lt ht.neg,rfl,?_⟩
    cases b
    · exact ⟨hr.trans_lt ht.edge.1,ht.edge.2.trans_le (neg_le_neg hw)⟩
    · exact ⟨hs.edge.1.trans_le hl,(neg_le_neg hk).trans_lt hs.edge.2⟩
  · have hv : 0 < s := hs.side
    have h := hs.right.le
    obtain ⟨hl,hk⟩ := falling hu.1 h
    obtain ⟨hr,hw⟩ := falling hu.2 (h.trans hu.1)
    refine ⟨hv.trans_le hu.1,ht.pos.trans_le hr,hk.trans_lt hs.neg,rfl,?_⟩
    cases b
    · exact ⟨hl.trans_lt hs.edge.1,hs.edge.2.trans_le (neg_le_neg hk)⟩
    · exact ⟨ht.edge.1.trans_le hr,(neg_le_neg hw).trans_lt ht.edge.2⟩

theorem Hit.wall_der (h : Hit b j F t) :
    HasDerivAt Contact.height (Low77.slope t/(Chart.m*K t)) t := by
  apply (((qd t).log h.pos.ne').add (((kd t).log h.neg.ne).div_const Chart.m)).congr_deriv
  unfold Low77.slope
  field_simp [Chart.m_pos.ne',h.pos.ne',h.neg.ne]

theorem Hit.deriv_ne (h : Hit b j F t) : deriv Contact.height t ≠ 0 := by
  rw [h.wall_der.deriv]
  exact div_ne_zero h.slope_ne (mul_ne_zero Chart.m_pos.ne' h.neg.ne)

private theorem impossible (hs : Hit b j F s) (ht : Hit b j F t) (h : s < t) : False := by
  have hd (u : ℝ) (hu : u ∈ Icc s t) := (between hs ht hu).wall_der.differentiableAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope Contact.height h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  rw [ht.level,hs.level,sub_self,zero_div] at he
  exact (between hs ht (Ioo_subset_Icc_self hu)).deriv_ne he

theorem Hit.unique (hs : Hit b j F s) (ht : Hit b j F t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (impossible hs ht h).elim
  · exact h
  · exact (impossible ht hs h).elim

theorem Hit.eq (h : Hit b j F t) : x b j F = t :=
  (Classical.epsilon_spec (p:=Hit b j F) ⟨t,h⟩).unique h

private theorem wall_analytic (h : Hit b j F t) : AnalyticAt ℝ Contact.height t := by
  have hq : AnalyticAt ℝ Q t := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hk : AnalyticAt ℝ K t := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  have he : Contact.height = (fun u => Real.log (Q u)+Real.log (-K u)/Chart.m) := by
    funext u
    rw [Real.log_neg_eq_log]
    rfl
  rw [he]
  exact (hq.log h.pos).add ((hk.neg.log (neg_pos.mpr h.neg)).div_const)

private theorem persists (h : Hit b j F t) : ∀ᶠ u in 𝓝 t, Hit b j (Contact.height u) u := by
  have hq := (qd t).continuousAt
  have hk := (kd t).continuousAt
  have hs : ∀ᶠ u in 𝓝 t, if j then 0 < u else u < 0 := by
    cases j
    · exact gt_mem_nhds h.side
    · exact lt_mem_nhds h.side
  have hd : ∀ᶠ u in 𝓝 t, Edge b (Q u) (-K u) := by
    cases b
    · exact (hq.eventually (gt_mem_nhds h.edge.1)).and (hk.neg.eventually (lt_mem_nhds h.edge.2))
    · exact (hq.eventually (lt_mem_nhds h.edge.1)).and (hk.neg.eventually (gt_mem_nhds h.edge.2))
  filter_upwards [hs,hq.eventually (lt_mem_nhds h.pos),hk.eventually (gt_mem_nhds h.neg),hd]
    with u h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,rfl,h₄⟩

private theorem inverse (h : Hit b j F t) :
    AnalyticAt ℝ (x b j) F ∧ HasDerivAt (x b j) (Chart.m*K t/Low77.slope t) F := by
  have ha := wall_analytic h
  have hd := ha.hasStrictDerivAt
  have hn := h.deriv_ne
  let g := hd.localInverse _ _ _ hn
  have hg : AnalyticAt ℝ g F := by rw [← h.level]; exact ha.analyticAt_localInverse hn
  have he : g F = t := by rw [← h.level]; exact (hd.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ z in 𝓝 F, Contact.height (g z) = z := by
    rw [← h.level]
    exact hd.eventually_right_inverse hn
  have hp : ∀ᶠ u in 𝓝 (g F), Hit b j (Contact.height u) u := by rw [he]; exact persists h
  have hj : x b j =ᶠ[𝓝 F] g := by
    filter_upwards [hr,hg.continuousAt.eventually hp] with z hz hi
    rw [hz] at hi
    exact hi.eq
  have hv : HasDerivAt g (deriv Contact.height t)⁻¹ F := by
    rw [← h.level]
    exact (hd.to_localInverse hn).hasDerivAt
  rw [h.wall_der.deriv,inv_div] at hv
  exact ⟨hg.congr hj.symm,hv.congr_of_eventuallyEq hj⟩

theorem Hit.x_der (h : Hit b j F t) :
    HasDerivAt (x b j) (Chart.m*K t/Low77.slope t) F := (inverse h).2

theorem Hit.smooth (h : Hit b j F t) : ContDiffAt ℝ 1 (x b j) F := (inverse h).1.contDiffAt




end
end Ring77

/-! # The annular equation has at most one root on each branch -/
namespace Ring77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {inner i : Bool} {F s z w : ℝ}

namespace Root

theorem nonzero (h : Root inner i F s z) : C i*z-Chart.m*kAt F z ≠ 0 := by
  cases inner
  · exact ne_of_lt h.sign
  · exact ne_of_gt h.sign

theorem axis_slope (i : Bool) (F : ℝ) (hz : 0 < z) :
    HasDerivAt (fun x => C i*x+kAt F x) ((C i*z-Chart.m*kAt F z)/z) z := by
  have h := (((Real.hasDerivAt_log hz.ne').const_sub F).const_mul Chart.m).exp
  apply (((hasDerivAt_id' z).const_mul (C i)).add h).congr_deriv
  unfold kAt
  field_simp
  ring

private theorem increasing (i : Bool) (F : ℝ) (hz : 0 < z) (h : z ≤ w) :
    C i*z-Chart.m*kAt F z ≤ C i*w-Chart.m*kAt F w := by
  have hk : kAt F w ≤ kAt F z := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hz h) _) Chart.m_pos.le)
  exact sub_le_sub (mul_le_mul_of_nonneg_left h (Low77.C_pos i).le)
    (mul_le_mul_of_nonneg_left hk Chart.m_pos.le)

private theorem not_lt (a : Root inner i F s z) (b : Root inner i F s w) : ¬ z < w := by
  intro h
  have hc : ContinuousOn (fun x => C i*x+kAt F x) (Icc z w) :=
    fun _ hx => (axis_slope i F (a.pos.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_zero h hc (a.eqn.trans b.eqn.symm)
  have hp := a.pos.trans hx.1
  rw [(axis_slope i F hp).deriv,div_eq_zero_iff] at he
  have hn := he.resolve_right hp.ne'
  cases inner
  · have hd : C i*w-Chart.m*kAt F w < 0 := b.sign
    linarith only [hn,hd,increasing i F hp hx.2.le]
  · have hd : 0 < C i*z-Chart.m*kAt F z := a.sign
    linarith only [hn,hd,increasing i F a.pos hx.1.le]

theorem unique (a : Root inner i F s z) (b : Root inner i F s w) : z = w :=
  le_antisymm (le_of_not_gt (not_lt b a)) (le_of_not_gt (not_lt a b))

theorem eq (h : Root inner i F s z) : Z inner i F s = z :=
  unique (Classical.epsilon_spec (p:=Root inner i F s) ⟨z,h⟩) h


end Root
end
end Ring77

/-! # Local differentiability of the two annular inverse branches -/
namespace Ring77.Root
open Quartic77.Fixed Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {inner i : Bool} {F s z : ℝ}

private theorem local_branch (h : Root inner i F s z) :
    ContDiffAt ℝ 1 (uncurry (Z inner i)) (F,s) ∧
    ∀ᶠ fs in 𝓝 (F,s), Root inner i fs.1 fs.2 (Z inner i fs.1 fs.2) := by
  let p := (F,s)
  let f := fun x : (ℝ × ℝ) × ℝ =>
    C i*x.2+kAt x.1.1 x.2 - (C i-1+d i*x.1.2^2)
  have hf : ContDiffAt ℝ 1 f (p,z) := by
    have hk : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => kAt x.1.1 x.2) (p,z) :=
      (contDiffAt_const.mul (contDiffAt_fst.fst.sub (contDiffAt_snd.log h.pos.ne'))).exp
    exact ((contDiffAt_const.mul contDiffAt_snd).add hk).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,z) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p z)
    have hq := ((axis_slope i F h.pos).sub_const (C i-1+d i*s^2)).hasFDerivAt_equiv
      (div_ne_zero h.nonzero h.pos.ne')
    exact ⟨_,hq.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = z := hf.implicitFunction_apply_self pn hinv
  have hp : 0 < g p := by rw [eg]; exact h.pos
  let N := fun v : ℝ × ℝ => C i*g v-Chart.m*kAt v.1 (g v)
  have hc : ContinuousAt N p := by
    have hk : ContinuousAt (fun v : ℝ × ℝ => kAt v.1 (g v)) p :=
      (continuousAt_const.mul (continuousAt_fst.sub (hg.continuousAt.log hp.ne'))).rexp
    exact (continuousAt_const.mul hg.continuousAt).sub (continuousAt_const.mul hk)
  have hn : ∀ᶠ v in 𝓝 p, if inner then 0 < N v else N v < 0 := by
    have he : N p = C i*z-Chart.m*kAt F z := by unfold N; rw [eg]
    cases inner
    · exact hc.eventually (gt_mem_nhds (he.symm ▸ h.sign))
    · exact hc.eventually (lt_mem_nhds (he.symm ▸ h.sign))
  have hh : ∀ᶠ v in 𝓝 p, Root inner i v.1 v.2 (g v) := by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hp),hn,
      hf.eventually_apply_implicitFunction pn hinv] with v hv hn he
    refine ⟨hv,?_,hn⟩
    change C i*g v+kAt v.1 (g v) - (C i-1+d i*v.2^2) =
      C i*z+kAt F z - (C i-1+d i*s^2) at he
    rw [h.eqn,sub_self] at he
    exact sub_eq_zero.mp he
  refine ⟨hg.congr_of_eventuallyEq (hh.mono fun _ hv => hv.eq),?_⟩
  filter_upwards [hh] with v hv
  rw [hv.eq]
  exact hv

theorem smooth (h : Root inner i F s z) : ContDiffAt ℝ 1 (uncurry (Z inner i)) (F,s) :=
  (local_branch h).1

theorem eventually (h : Root inner i F s z) :
    ∀ᶠ fs in 𝓝 (F,s), Root inner i fs.1 fs.2 (Z inner i fs.1 fs.2) :=
  (local_branch h).2

theorem zF_der (h : Root inner i F s z) :
    HasDerivAt (fun f => Z inner i f s)
      (-(Chart.m*kAt F z)*z/(C i*z-Chart.m*kAt F z)) F := by
  let g := fun f => Z inner i f s
  have he : g F = z := h.eq
  have hg : DifferentiableAt ℝ g F :=
    (h.smooth.comp (f:=fun f => (f,s)) F (by fun_prop)).differentiableAt_one
  have hk := (((hasDerivAt_id' F).sub (hg.hasDerivAt.log (he.trans_ne h.pos.ne'))).const_mul Chart.m).exp
  have hc : ContinuousAt (fun f => (f,s)) F := by fun_prop
  have ha : (fun f => C i*g f+kAt f (g f)) =ᶠ[𝓝 F] (fun _ => C i-1+d i*s^2) :=
    (hc.eventually h.eventually).mono fun _ hx => hx.eqn
  have hz := ((hg.hasDerivAt.const_mul (C i)).add hk).unique
    ((hasDerivAt_const F (C i-1+d i*s^2)).congr_of_eventuallyEq ha)
  change C i*deriv g F+kAt F (g F)*(Chart.m*(1-deriv g F/g F)) = 0 at hz
  rw [he] at hz
  apply hg.hasDerivAt.congr_deriv
  apply (eq_div_iff h.nonzero).mpr
  field_simp [h.pos.ne'] at hz
  linarith only [hz]



end
end Ring77.Root

/-! # Recovery of both axis roots from a point on an annular level -/
namespace Ring77
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW delta height)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F t u w : ℝ}

theorem C_bounds (i : Bool) : 1 ≤ C i ∧ C i ≤ 13 := by
  cases i
  · change 1 ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ 13
    constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]
  · change 1 ≤ (Data.q:ℝ) ∧ (Data.q:ℝ) ≤ 13
    constructor <;> linarith only [Chart.q_bounds.1,Chart.q_bounds.2]

theorem Edge.sign {z k : ℝ} (he : Edge b z k) (hz : 0 < z) (hk : 0 < k) (i : Bool) :
    if b then 0 < C i*z-Chart.m*k else C i*z-Chart.m*k < 0 := by
  cases b
  · change z < 6/1000 ∧ 6/1000 < k at he
    change C i*z-Chart.m*k < 0
    have ht := mul_le_mul_of_nonneg_right (C_bounds i).2 hz.le
    have hu := mul_le_mul_of_nonneg_right Chart.m_bounds.1.le hk.le
    linarith only [ht,hu,he.1,he.2]
  · change 6/1000 < z ∧ k < 1/10^30 at he
    change 0 < C i*z-Chart.m*k
    have ht := mul_le_mul_of_nonneg_right (C_bounds i).1 hz.le
    have hu := mul_le_mul_of_nonneg_right Chart.m_bounds.2.le hk.le
    linarith only [ht,hu,he.1,he.2]

theorem point_root (i : Bool) (hp : 0 < Aux.Q u w) (hn : Aux.K u w < 0)
    (hf : height u w = F) (he : Edge b (Aux.Q u w) (-Aux.K u w)) :
    Root b i F (if i then u else w) (Aux.Q u w) := by
  refine ⟨hp,?_,?_⟩
  · rw [kAt_eq hn hf]
    cases i <;> simp only [C,d,Bool.false_eq_true,if_false,if_true,Aux.Q,Aux.K,delta] <;> ring
  · rw [kAt_eq hn hf]
    exact he.sign hp (neg_pos.mpr hn) i

theorem Hit.root (ht : Hit b j F t) (i : Bool) : Root b i F (X i t) (Q t) := by
  have hg := point_root (u:=wallU t) (w:=wallW t) i ht.pos ht.neg ht.level ht.edge
  cases i <;> exact hg

theorem power (F : ℝ) {z : ℝ} (hz : 0 < z) : z^Chart.m*kAt F z = weight F := by
  rw [Real.rpow_def_of_pos hz,kAt,← Real.exp_add,weight]
  congr 1
  ring

theorem Hit.kAt_eq (ht : Hit b j F t) : kAt F (Q t) = -K t :=
  Peak77.Nominal.kAt_eq ht.neg ht.level

theorem Hit.power (ht : Hit b j F t) : (Q t)^Chart.m*(-K t) = weight F := by
  rw [← ht.kAt_eq]
  exact Ring77.power F ht.pos

end
end Ring77

/-! # The partial-fraction primitive on the exterior wall segments -/
namespace Low77.Fractions
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem gaps (hk : K t < 0) : t-epX false ≠ 0 ∧ epX true-t ≠ 0 := by
  rw [K_split] at hk
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk.ne).1).2,(mul_ne_zero_iff.mp hk.ne).2⟩

private theorem exterior_R (hq : 0 < Q t) (hk : K t < 0) :
    R t = (S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2 + sl/(t-epX false) - sr/(epX true-t) := by
  have h₁ : R t = N t / (K t*Q t^2) - (Data.g:ℝ)*Chart.m*Q' t/Q t^2 := by
    unfold R Late77.num
    rw [N_eq]
    field_simp [Chart.m_pos.ne',hk.ne]
  obtain ⟨hl,hr⟩ := gaps hk
  rw [h₁,divided,affine,K_split]
  field_simp [Quartic77.Fixed.Dyadic.Contact.a_pos.ne']
  ring

private theorem exlog_der (hq : 0 < Q t) :
    HasDerivAt (fun x => Real.log (root+x)-Real.log (root-x)) (2*root/Q t) t := by
  obtain ⟨hl,hr⟩ := root_dist hq
  have h := hasDerivAt_id' t
  apply (((h.const_add root).log hl.ne').sub ((h.const_sub root).log hr.ne')).congr_deriv
  field_simp
  rw [Qpoly,← root_sq]
  ring

private theorem exreg_der (hq : 0 < Q t) :
    HasDerivAt regular ((S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2) t := by
  have h := (hasDerivAt_const_mul l0 (x:=t)).add_const l1
  have h₂ := (hasDerivAt_const_mul y4 (x:=t)).add (h.div (qd t) hq.ne')
  have h₃ := h₂.add (((qd t).log hq.ne').const_mul l2)
  apply (h₃.add ((exlog_der hq).const_mul l3)).congr_deriv
  unfold S l0 l1 l2 l3 d0 d2
  field_simp [root_pos.ne',Z0p.ne']
  rw [Qpoly,Q']
  ring

theorem exterior_der (hq : 0 < Q t) (hk : K t < 0) : HasDerivAt primitive (R t) t := by
  obtain ⟨hl,hr⟩ := gaps hk
  have h := hasDerivAt_id' t
  have h₁ := ((h.sub_const (epX false)).log hl).const_mul sl
  have h₂ := ((h.const_sub (epX true)).log hr).const_mul sr
  apply (((exreg_der hq).add h₁).add h₂).congr_deriv
  rw [exterior_R hq hk]
  ring

end
end Low77.Fractions

namespace Ring77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set MeasureTheory
open ChordForm (wallU wallW wallPsi)
open Low77 (Q' K' R adjust)
open Late77 (Q_der K_der T_der omega)
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

private theorem adjust_der (hq : 0 < Q t) (hk : K t < 0) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne)
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,Late77.num,Pi.mul_apply]
  field_simp [hk.ne]
  ring

private theorem psi_cont (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt wallPsi t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne
  have hd := mul_ne_zero hq' hk'
  rw [show wallPsi = fun t =>
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) from funext psi_eq]
  unfold omega K' Q' Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

def wallPot (t : ℝ) := cut t + adjust t

theorem wallPot_der (hq : 0 < Q t) (hk : K t < 0) : HasDerivAt wallPot (wallPsi t) t :=
  ((Low77.Fractions.exterior_der hq hk).add (adjust_der hq hk)).congr_deriv (by ring)

theorem wallPot_integral (p : Peak77.Nominal.Curve) {a b : ℝ} (ho : a ≤ b)
    (he : ∀ s ∈ Icc a b, p.u s = wallU (p.x s) ∧ p.w s = wallW (p.x s)) :
    (∫ s in a..b, -p.pull s) = wallPot (p.x a) - wallPot (p.x b) := by
  have hr (v : ℝ) (hv : v ∈ uIcc (p.x a) (p.x b)) : 0 < Q v ∧ K v < 0 := by
    obtain ⟨s,hs,rfl⟩ := intermediate_value_uIcc
      (fun s _ => (p.x_smooth s).continuousAt.continuousWithinAt) hv
    rw [uIcc_of_le ho] at hs
    have h := p.pos s
    rw [(he s hs).1,(he s hs).2] at h
    exact h
  have ht : IntervalIntegrable wallPsi volume (p.x a) (p.x b) :=
    ContinuousOn.intervalIntegrable (fun s hs => (psi_cont (hr s hs).1 (hr s hs).2).continuousWithinAt)
  rw [intervalIntegral.integral_neg,p.wall ho he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => wallPot_der (hr s hs).1 (hr s hs).2) ht]
  ring

end
end Ring77
