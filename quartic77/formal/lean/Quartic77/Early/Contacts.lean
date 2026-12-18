import Quartic77.Exterior.PKCore
import Quartic77.Macro.LOData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/- Adapted from Quartic75.Exterior PEData, PEContactBase, PEContact, PEContactSlope, PEContactBranches, PEContactDeriv. -/


/-! # The three lower peak tests far from tangency -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

export Peak77 (p q c d e)
export Peak77.Nominal (Turns Contacts kAt uAbs wAbs uD wD)
export Quartic77.Fixed.Dyadic.ChordForm (wallU wallW H₁ H₂ delta)
export Late77 (Q K Q' K' B R)
export EllipseRef77 (A L epX)
export Low77 (weight)

def h (F : ℝ) := Peak77.F0-F
def test (F : ℝ) := Peak77.Nominal.test false (h F)
def a (F : ℝ) := (Peak77.Nominal.turns F).1
def b (F : ℝ) := (Peak77.Nominal.turns F).2
def l (F : ℝ) := (Peak77.Nominal.contacts F).1
def r (F : ℝ) := (Peak77.Nominal.contacts F).2
def Z (F : ℝ) := Q (l F)
def Y (F : ℝ) := Q (r F)
def Yp := Q (epX true)
def Ym := Q (epX false)

def Window (F : ℝ) : Prop := 49/1000 ≤ Real.exp F ∧ Real.exp F ≤ 79/100

structure Good (F : ℝ) : Prop where
  turns : Turns F (a F) (b F)
  contacts : Contacts F (l F) (r F)
  small : 48/1000 < a F
  lower : a F < Z F
  zl : Z F < 80/100
  yr : 904/1000 < Y F
  upper : Y F < b F
  left : -94/100 < l F ∧ l F < -35/100
  right : epX false - 1/10^85 < r F ∧ r F < epX false
  crest : A - 1/10^100 < b F ∧ b F < A

def ue (z : ℝ) := Real.sqrt ((q*(1-z)-1)/delta)
def we (z : ℝ) := Real.sqrt ((1-p+p*z)/delta)
def eU (z : ℝ) := z^(Chart.m-2:ℝ)*H₂ z*ue z
def eW (z : ℝ) := z^(Chart.m-2:ℝ)*H₁ z*we z
def eu (x : ℝ) := Q x ^ Chart.m * B x
def S (x : ℝ) := eu x + (∫ z in L..A, eU z) + (∫ z in Q x..A, eU z) + ∫ z in L..Q x, eW z
def Sp := eu (epX true) + (∫ z in L..Yp, eU z) - ∫ z in L..Yp, eW z

end
end Early77

/-! # Location estimates for the three earlier peak windows -/
namespace Early77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
set_option autoImplicit false
set_option exponentiation.threshold 2200
variable {F s : ℝ}
local notation "m" => Chart.m

namespace Locate
def left := Icc (-94/100:ℝ) (-35/100)
def right := Icc (epX false-1/10^85) (epX false)

theorem contact_a : 2 ≤ Contact.a := by
  linarith only [Low77.a_range.1]

theorem Kfact (s : ℝ) : -K s = Contact.a*(epX false-s)*(epX true-s) := by
  rw [Low77.K_split]
  ring

theorem kl (hs : s ∈ left) : 1/2 < -K s ∧ -K s ≤ 6 := by
  have h1 : 22/100 ≤ epX false-s := by linarith only [hs.2,Low77.ep_left.1]
  have h2 : 12/10 ≤ epX true-s := by linarith only [hs.2,Low77.ep_right.1]
  have h3 : epX false-s ≤ 1 := by linarith only [hs.1,Low77.ep_left.2]
  have h4 : epX true-s ≤ 2 := by linarith only [hs.1,Low77.ep_right.2]
  have hp : 0 ≤ epX false-s := by linarith only [h1]
  have hq : 0 ≤ epX true-s := by linarith only [h2]
  rw [Kfact]
  have ht := mul_le_mul contact_a h1 (by norm_num) Contact.a_pos.le
  have hu := mul_le_mul (show Contact.a ≤ 3 by linarith only [Low77.a_range.2]) h3 hp (by norm_num)
  constructor
  · exact lt_of_lt_of_le (by norm_num) (mul_le_mul ht h2 (by norm_num) (mul_nonneg Contact.a_pos.le hp))
  · linarith only [mul_le_mul hu h4 hq (by norm_num)]

theorem kr (hs : s ∈ right) : (epX false-s) ≤ -K s ∧ -K s ≤ 6/10^85 := by
  have h1 := sub_nonneg.mpr hs.2
  have h2 : epX false-s ≤ 1/10^85 := by linarith only [hs.1]
  have h3 : 1 ≤ epX true-s := by linarith only [hs.2,Low77.ep_left.2,Low77.ep_right.1]
  have h4 : epX true-s ≤ 2 := by linarith only [hs.1,Low77.ep_left.1,Low77.ep_right.2]
  have hp := mul_nonneg Contact.a_pos.le h1
  have hq := mul_le_mul (show Contact.a ≤ 3 by linarith only [Low77.a_range.2]) h2 h1 (by norm_num)
  rw [Kfact]
  constructor
  · exact (le_mul_of_one_le_left h1 (by linarith only [contact_a])).trans (le_mul_of_one_le_right hp h3)
  · linarith only [mul_le_mul hq h4 (show 0 ≤ epX true-s by linarith only [h3]) (by positivity)]

theorem ql (hs : s ∈ left) : 3/100 < Q s ∧ Q s < 1 := by
  rw [Low77.Q_eq]
  change 3/100 < 1-d^2-s^2 ∧ 1-d^2-s^2 < 1
  constructor <;> nlinarith only [hs.1,hs.2,Peak77.d_bounds.1,Peak77.d_bounds.2]

theorem qr (hs : s ∈ right) : 904/1000 < Q s ∧ Q s < 9046/10000 := by
  have ha : -1234/10000 ≤ s := by linarith only [hs.1,Low77.ep_left.1]
  have hb : s ≤ -1233/10000 := by linarith only [hs.2,Low77.ep_left.2]
  rw [Low77.Q_eq]
  change 904/1000 < 1-d^2-s^2 ∧ 1-d^2-s^2 < 9046/10000
  constructor <;> nlinarith only [ha,hb,Peak77.d_sharp.1,Peak77.d_sharp.2]

theorem crest : 9046/10000 < A-1/10^100 ∧ A < 1 := by
  have hl := one_div_le_one_div_of_le (show (0:ℝ)<10491/1000 by norm_num) Peak77.q_bounds.1.le
  have hu := one_div_pos.mpr Peak77.Coords.q_pos
  change 9046/10000 < 1-1/q-1/10^100 ∧ 1-1/q < 1
  constructor <;> linarith only [hl,hu]

theorem gap_eq (s : ℝ) : PK77.Move.gap s = q*(A-s) := by
  change q*(1-s)-1 = q*(1-1/q-s)
  field_simp [Peak77.Coords.q_pos.ne']
  ring

theorem interior (hs : s ∈ left) : 0 < PK77.Move.gap (Q s)+K s := by
  have hu : wallU s < 0 := by
    rw [show wallU s = c*s+e*d by unfold wallU Aux.U c e d Data.c Data.e Data.d; ring]
    nlinarith only [Peak77.c_bounds.1,hs.2,Peak77.d_bounds.1,Peak77.d_bounds.2,Peak77.e_bounds.2]
  have hd : PK77.Move.gap (Q s)+K s = delta*(wallU s)^2 := by
    unfold PK77.Move.gap PK77.q Peak77.q Q K Contact.Q Contact.K Chart.Q Chart.K Aux.Q Aux.K
      delta wallU Data.q
    ring
  rw [hd]
  exact mul_pos ChordForm.delta_pos (sq_pos_of_neg hu)

theorem height {s : ℝ} (he : -K s = kAt F (Q s)) : Contact.height s = F := by
  change Real.log (Q s) + Real.log (K s)/m = _
  rw [←Real.log_neg_eq_log (K s),he,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

theorem small (hf : Window F) (hs : 904/1000 ≤ s) : kAt F s < 1/10^106 := by
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hv : Real.exp F / s ≤ 7/8 := (div_le_iff₀ hp).mpr (by linarith only [hf.2,hs])
  have he := Real.log_le_log (div_pos (Real.exp_pos F) hp) hv
  rw [Real.log_div (Real.exp_pos F).ne' hp.ne',Real.log_exp] at he
  have hh : m*(F-Real.log s) ≤ (2000:ℕ)*Real.log (7/8) :=
    (mul_le_mul_of_nonneg_left he Chart.m_pos.le).trans
    (mul_le_mul_of_nonpos_right (by push_cast; linarith only [Chart.m_bounds.1])
      (Real.log_nonpos (by norm_num) (by norm_num)))
  have hu := Real.exp_le_exp.mpr hh
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<7/8)] at hu
  exact hu.trans_lt (by norm_num)

theorem large (hf : Window F) (hp : 0 < s) (hs : s ≤ 48/1000) : 13 < kAt F s := by
  have hv : 49/48 ≤ Real.exp F / s := (le_div_iff₀ hp).mpr (by linarith only [hf.1,hs])
  have he := Real.log_le_log (by norm_num : (0:ℝ)<49/48) hv
  rw [Real.log_div (Real.exp_pos F).ne' hp.ne',Real.log_exp] at he
  have hx := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<49/48 by norm_num)
  have h₁ : 1/56 ≤ F - Real.log s := by linarith only [hx,he]
  have h₂ := mul_le_mul Chart.m_bounds.1.le h₁ (by norm_num) Chart.m_pos.le
  unfold kAt
  linarith only [h₂,Real.add_one_le_exp (m*(F-Real.log s))]

end Locate
end
end Early77

/-! # Existence of all four contacts on the three earlier peak windows -/
namespace Early77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open PK77.Move (gap)
open Peak77.Nominal (kAt_pos)
set_option autoImplicit false
variable {F s : ℝ}
local notation "m" => Chart.m

namespace Locate

private theorem crossing {f : ℝ → ℝ} {lo hi : ℝ}
    (hl : lo ≤ hi) (hc : ContinuousOn f (Icc lo hi))
    (he : f lo < 0 ∧ 0 < f hi ∨ 0 < f lo ∧ f hi < 0) :
    ∃ u ∈ Ioo lo hi, f u = 0 := by
  obtain ⟨u,hu,he'⟩ : ∃ u ∈ Icc lo hi, f u = 0 := by
    rcases he with h | h
    · exact intermediate_value_Icc hl hc ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hl hc ⟨h.2.le,h.1.le⟩
  have h₁ : lo ≠ u := by rintro rfl; rw [he'] at he; rcases he with h|h <;> exact lt_irrefl _ h.1
  have h₂ : u ≠ hi := by rintro rfl; rw [he'] at he; rcases he with h|h <;> exact lt_irrefl _ h.2
  exact ⟨u,⟨hu.1.lt_of_ne h₁,hu.2.lt_of_ne h₂⟩,he'⟩

private def contact (F s : ℝ) := -K s-kAt F (Q s)
private def turn (F s : ℝ) := gap s-kAt F s

private theorem level_c (hz : 0 < s) : ContinuousAt (kAt F) s :=
  (continuousAt_const.mul (continuousAt_const.sub (Real.continuousAt_log hz.ne'))).rexp

private theorem contact_c {J : Set ℝ} (hh : ∀ s ∈ J, 0 < Q s) : ContinuousOn (contact F) J := by
  intro s hs
  have hd := (level_c (F:=F) (hh s hs)).comp (Late77.Wall.qd s).continuousAt
  exact ((Late77.Wall.kd s).continuousAt.neg.sub hd).continuousWithinAt

private theorem turn_c {u v : ℝ} (hh : 0 < u) : ContinuousOn (turn F) (Icc u v) := fun s hs =>
  ((PK77.Move.gap_der s).continuousAt.sub (level_c (hh.trans_le hs.1))).continuousWithinAt

private theorem find_left (hf : Window F) :
    ∃ s ∈ Ioo (-94/100:ℝ) (-35/100), -K s = kAt F (Q s) ∧ 48/1000 < Q s ∧ Q s < 80/100 := by
  have h1 : (-94/100:ℝ) ∈ left := by norm_num [left]
  have h2 : (-352/1000:ℝ) ∈ left := by norm_num [left]
  have h3 : Q (-94/100) < 48/1000 := by
    rw [Low77.Q_eq]
    change 1-d^2-(-94/100)^2 < 48/1000
    nlinarith only [Peak77.d_bounds.1]
  have h4 : 794/1000 ≤ Q (-352/1000) := by
    rw [Low77.Q_eq]
    change 794/1000 ≤ 1-d^2-(-352/1000)^2
    nlinarith only [Peak77.d_bounds.1,Peak77.d_bounds.2]
  have hc : ContinuousOn (contact F) (Icc (-94/100:ℝ) (-352/1000)) :=
    contact_c (fun s hs => lt_trans (by norm_num) (ql ⟨hs.1,hs.2.trans h2.2⟩).1)
  have hl : contact F (-94/100) < 0 := by
    have ht := large hf (lt_trans (by norm_num) (ql h1).1) h3.le
    unfold contact
    linarith only [ht,(kl h1).2]
  have hr : 0 < contact F (-352/1000) := by
    have hq : 0 < Q (-352/1000) := lt_of_lt_of_le (by norm_num) h4
    have hv : Real.exp F / Q (-352/1000) ≤ 996/1000 := (div_le_iff₀ hq).mpr (by linarith only [hf.2,h4])
    have hx := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos F) hq)
    rw [Real.log_div (Real.exp_pos F).ne' hq.ne',Real.log_exp] at hx
    have he : kAt F (Q (-352/1000)) ≤ 1/2 := by
      rw [kAt,Chart.m_eq,←Real.exp_log (by norm_num : (0:ℝ)<1/2),Real.exp_le_exp]
      linarith only [hx,hv,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact sub_pos.mpr (he.trans_lt (kl h2).1)
  obtain ⟨s,hs,he⟩ := crossing (by norm_num) hc (Or.inl ⟨hl,hr⟩)
  have hz : s ∈ left := ⟨hs.1.le,hs.2.le.trans h2.2⟩
  have he' : -K s = kAt F (Q s) := sub_eq_zero.mp he
  refine ⟨s,⟨hs.1,hs.2.trans_le h2.2⟩,he',?_,?_⟩
  · by_contra! hn
    linarith only [large hf (lt_trans (by norm_num) (ql hz).1) hn,he',(kl hz).2]
  · rw [Low77.Q_eq]
    change 1-d^2-s^2 < 80/100
    nlinarith only [hs.2,Peak77.d_bounds.1]

private theorem find_right (hf : Window F) :
    ∃ s ∈ Ioo (epX false-1/10^85) (epX false), -K s = kAt F (Q s) := by
  have ha : epX false-1/10^85 ≤ epX false := sub_le_self _ (by positivity)
  have hb : epX false-1/10^85 ∈ right := ⟨le_rfl,ha⟩
  have hc : ContinuousOn (contact F) right := contact_c (fun _ hs => lt_trans (by norm_num) (qr hs).1)
  have hl : 0 < contact F (epX false-1/10^85) := by
    unfold contact
    linarith only [small hf (qr hb).1.le,(kr hb).1]
  have hr : contact F (epX false) < 0 := by
    unfold contact
    rw [show K (epX false) = 0 from EllipseRef77.epX_K false,neg_zero]
    exact sub_neg.mpr (kAt_pos _ _)
  obtain ⟨s,hs,he⟩ := crossing ha hc (Or.inr ⟨hl,hr⟩)
  exact ⟨s,hs,sub_eq_zero.mp he⟩

private theorem find_lower (hf : Window F) (hs : s ∈ left) (he : -K s = kAt F (Q s))
    (hz : 48/1000 < Q s) : ∃ u ∈ Ioo (48/1000:ℝ) (Q s), gap u = kAt F u := by
  have hl : turn F (48/1000) < 0 := by
    change q*(1-48/1000)-1-kAt F (48/1000) < 0
    linarith only [Peak77.q_bounds.2,large hf (show (0:ℝ)<48/1000 by norm_num) le_rfl]
  have hr : 0 < turn F (Q s) := by
    rw [turn,← he,sub_neg_eq_add]
    exact interior hs
  obtain ⟨u,hu,h⟩ := crossing hz.le (turn_c (by norm_num)) (Or.inl ⟨hl,hr⟩)
  exact ⟨u,hu,sub_eq_zero.mp h⟩

private theorem find_upper (hf : Window F) :
    ∃ v ∈ Ioo (A-1/10^100) A, gap v = kAt F v := by
  have hp := crest.1
  have hl : 0 < turn F (A-1/10^100) := by
    rw [turn,gap_eq]
    linarith only [small hf (show 904/1000 ≤ A-1/10^100 by linarith only [hp]),Peak77.q_bounds.1]
  have hr : turn F A < 0 := by rw [turn,gap_eq,sub_self,mul_zero]; exact sub_neg.mpr (kAt_pos _ _)
  obtain ⟨v,hv,h⟩ := crossing (sub_le_self _ (by positivity))
    (turn_c (lt_trans (by norm_num) hp)) (Or.inr ⟨hl,hr⟩)
  exact ⟨v,hv,sub_eq_zero.mp h⟩

end Locate

theorem Window.good (hf : Window F) : Good F := by
  obtain ⟨s,hs,h1,h2,h3⟩ := Locate.find_left hf
  obtain ⟨t,ht,h4⟩ := Locate.find_right hf
  have h5 := Locate.qr (Ioo_subset_Icc_self ht)
  have hc : Contacts F s t := ⟨by linarith only [hs.2,ht.1,Low77.ep_left.1],
    by linarith only [ht.2,Low77.ep_left.2],
    ⟨lt_trans (by norm_num) h2,neg_pos.mp (h1.symm ▸ kAt_pos F (Q s))⟩,
    ⟨lt_trans (by norm_num) h5.1,neg_pos.mp (h4.symm ▸ kAt_pos F (Q t))⟩,
    Locate.height h1,Locate.height h4⟩
  obtain ⟨u,hu,h6⟩ := Locate.find_lower hf (Ioo_subset_Icc_self hs) h1 h2
  obtain ⟨v,hv,h7⟩ := Locate.find_upper hf
  have h8 := h5.2.trans (Locate.crest.1.trans hv.1)
  have hh : Turns F u v := ⟨lt_trans (by norm_num) hu.1,by linarith only [hu.2,h3,h5.1,h8],h6,h7⟩
  have h9 : l F = s := congrArg Prod.fst hc.eq
  have h10 : r F = t := congrArg Prod.snd hc.eq
  have h11 : a F = u := congrArg Prod.fst hh.eq
  have h12 : b F = v := congrArg Prod.snd hh.eq
  subst s
  subst t
  subst u
  subst v
  exact ⟨hh,hc,hu.1,hu.2,h3,h5.1,h8,hs,ht,hv⟩

end
end Early77

/-! # Transversality of the four earlier peak contacts -/
namespace Early77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
open PK77.Move (gap det)
open PK77 (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

def wallRate (u : ℝ) := m*Q u*K u/den u
def turnRate (u : ℝ) := m*gap u*u/det u

namespace Locate

theorem pos_a (ht : Good F) : 0 < a F := ht.turns.pos
theorem pos_b (ht : Good F) : 0 < b F := ht.turns.pos.trans ht.turns.order
theorem pos_gap (hu : u < A) : 0 < gap u := by rw [gap_eq]; exact mul_pos Peak77.Coords.q_pos (sub_pos.mpr hu)
theorem gap_a (ht : Good F) : 1 ≤ gap (a F) := by
  have h : 20/100 ≤ 1-a F := by linarith only [ht.zl,ht.lower]
  have hh := mul_le_mul Peak77.q_bounds.1.le h (by norm_num) Peak77.Coords.q_pos.le
  change 1 ≤ q*(1-a F)-1
  linarith only [hh]
theorem gap_b (ht : Good F) : gap (b F) ≤ 13/10^100 := by
  rw [gap_eq]
  have hh := mul_le_mul Peak77.q_bounds.2.le (show A-b F ≤ 1/10^100 by linarith only [ht.crest.1])
    (sub_pos.mpr ht.crest.2).le (by norm_num)
  linarith only [hh]

theorem a_lower (ht : Good F) : 1 ≤ det (a F) ∧ m*gap (a F) ≤ 2*det (a F) := by
  have hl := mul_le_mul Chart.m_bounds.1.le (gap_a ht) (by norm_num) Chart.m_pos.le
  have hu := mul_le_mul Peak77.q_bounds.2.le (ht.lower.trans ht.zl).le ht.turns.pos.le (by norm_num)
  change 1 ≤ m*gap (a F)-q*a F ∧ m*gap (a F) ≤ 2*(m*gap (a F)-q*a F)
  constructor <;> linarith only [hl,hu]

theorem b_upper (ht : Good F) : det (b F) ≤ -1 := by
  have hl := mul_le_mul Peak77.q_bounds.1.le (ht.yr.trans ht.upper).le (by norm_num) Peak77.Coords.q_pos.le
  have hu := mul_le_mul Chart.m_bounds.2.le (gap_b ht) (pos_gap ht.crest.2).le (by norm_num)
  change m*gap (b F)-q*b F ≤ -1
  linarith only [hl,hu]

theorem kp_size (h1 : -1 ≤ u) (h2 : u ≤ 0) : 16/10 ≤ K' u ∧ K' u ≤ 9 := by
  unfold K'
  have hu := mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le h2
  have hl := mul_le_mul_of_nonneg_left h1 Contact.a_pos.le
  constructor <;> linarith only [hu,hl,(show Contact.a ≤ 3 by linarith only [Low77.a_range.2]),Low77.b_range.1,Low77.b_range.2]

theorem l_upper (ht : Good F) : den (l F) ≤ -1 ∧ m*(-K (l F)) ≤ 2*(-den (l F)) := by
  have hl := (kl (Ioo_subset_Icc_self ht.left)).1
  have hs := kp_size (u:=l F) (by linarith only [ht.left.1]) (by linarith only [ht.left.2])
  have hu := mul_le_mul (ql (Ioo_subset_Icc_self ht.left)).2.le hs.2 (by linarith only [hs.1]) (by norm_num)
  have hh := mul_le_mul Chart.m_bounds.1.le hl.le (by norm_num) Chart.m_pos.le
  have hv : 7/10 ≤ Q' (l F) := by unfold Q'; linarith only [ht.left.2]
  have hm := mul_le_mul_of_nonneg_left hv (mul_nonneg Chart.m_pos.le (by linarith only [hl] : 0 ≤ -K (l F)))
  change Q (l F)*K' (l F)+m*K (l F)*Q' (l F) ≤ -1 ∧
    m*(-K (l F)) ≤ 2*(-(Q (l F)*K' (l F)+m*K (l F)*Q' (l F)))
  constructor <;> linarith only [hu,hh,hm]

theorem r_lower (ht : Good F) : 1 ≤ den (r F) := by
  have hl := (kr (Ioo_subset_Icc_self ht.right)).2
  have hr : -1 ≤ r F := by linarith only [ht.right.1,Low77.ep_left.1]
  have hs := kp_size hr ht.contacts.neg.le
  have hu := mul_le_mul (qr (Ioo_subset_Icc_self ht.right)).1.le hs.1 (by norm_num) ht.contacts.right.1.le
  have hh := mul_le_mul Chart.m_bounds.2.le hl (neg_nonneg.mpr ht.contacts.right.2.le) (by norm_num)
  have hv : 0 ≤ Q' (r F) ∧ Q' (r F) ≤ 2 := by unfold Q'; constructor <;> linarith only [hr,ht.contacts.neg]
  have hm := mul_le_mul hh hv.2 hv.1 (by positivity)
  change 1 ≤ Q (r F)*K' (r F)+m*K (r F)*Q' (r F)
  linarith only [hu,hm]

/-- The scalar inverse is twice continuously differentiable. -/
theorem branch {f : ℝ → ℝ} {d : ℝ} (hf : ContDiffAt ℝ 2 f u) (hd : HasDerivAt f d u)
    (hn : d ≠ 0) (he : f u = F) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g d⁻¹ F ∧ ∀ᶠ v in 𝓝 F, f (g v) = v := by
  subst F
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hs := hf.hasStrictDerivAt h₂
  rw [hd.deriv] at hs
  exact ⟨hs.localInverse _ _ _ hn,(hs.eventually_left_inverse hn).self_of_nhds,
    hf.to_localInverse (hd.hasFDerivAt_equiv hn) h₂,(hs.to_localInverse hn).hasDerivAt,
    hs.eventually_right_inverse hn⟩

end Locate
end
end Early77

/-! # Continuation of the nominal pairs -/
namespace Early77.Locate
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
open PK77.Move (gap det base base_der)
open PK77 (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

structure Pair (v w rate : ℝ → ℝ) (P : ℝ → ℝ → ℝ → Prop) (F : ℝ) : Prop where
  first : ContDiffAt ℝ 2 v F
  second : ContDiffAt ℝ 2 w F
  d1 : HasDerivAt v (rate (v F)) F
  d2 : HasDerivAt w (rate (w F)) F
  near : ∀ᶠ z in 𝓝 F, P z (v z) (w z)

private theorem wall_branch (hq : 0 < Q u) (hk : K u < 0) (hn : den u ≠ 0) (he : Contact.height u = F) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (wallRate u) F ∧
      ∀ᶠ z in 𝓝 F, (0 < Q (g z) ∧ K (g z) < 0) ∧ Contact.height (g z) = z := by
  have hqc : ContDiffAt ℝ 2 Q u := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 2 K u := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  have hc : ContDiffAt ℝ 2 Contact.height u := (hqc.log hq.ne').add ((hkc.log hk.ne).div_const m)
  have hd := PK77.Move.wall_der hq hk
  obtain ⟨g,hg,hp,hs,hv⟩ := branch hc hd
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hq.ne') hk.ne)) he
  rw [inv_div] at hs
  refine ⟨g,hg,hp,hs,?_⟩
  rw [← hg] at hq hk
  have h1 := (Late77.Wall.qd (g F)).continuousAt.comp hp.continuousAt
  have h2 := (Late77.Wall.kd (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hv,h1.eventually (lt_mem_nhds hq),h2.eventually (gt_mem_nhds hk)] with z hz h3 h4
  exact ⟨⟨h3,h4⟩,hz⟩

theorem walls (ht : Good F) : Pair l r wallRate Contacts F := by
  have hl : den (l F) ≠ 0 := by linarith only [(l_upper ht).1]
  have hr : den (r F) ≠ 0 := by linarith only [r_lower ht]
  obtain ⟨v,hv,cv,dv,pv⟩ := wall_branch ht.contacts.left.1 ht.contacts.left.2 hl ht.contacts.lo
  obtain ⟨w,hw,cw,dw,pw⟩ := wall_branch ht.contacts.right.1 ht.contacts.right.2 hr ht.contacts.hi
  have ha : v F < w F := by rw [hv,hw]; exact ht.contacts.order
  have hb : w F < 0 := hw ▸ ht.contacts.neg
  have hs : ∀ᶠ z in 𝓝 F, l z = v z ∧ r z = w z ∧ Contacts z (l z) (r z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha,
      cw.continuousAt.eventually (gt_mem_nhds hb)] with z h1 h2 h3 h4
    have hc : Contacts z (v z) (w z) := ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : l z = v z := congrArg Prod.fst hc.eq
    have h6 : r z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : l =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : r =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩

private theorem turn_branch (hu : 0 < u) (he : gap u = kAt F u) (hn : det u ≠ 0) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (turnRate u) F ∧
      ∀ᶠ z in 𝓝 F, 0 < g z ∧ gap (g z) = kAt z (g z) := by
  have hh : 0 < gap u := he.symm ▸ Real.exp_pos _
  have hg : ContDiffAt ℝ 2 gap u := by unfold gap; fun_prop
  have hc : ContDiffAt ℝ 2 base u := (contDiffAt_id.log hu.ne').add ((hg.log hh.ne').div_const m)
  have hb : base u = F := by
    rw [base,he,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
    ring
  obtain ⟨g,hv,hp,hs,hw⟩ := branch hc (base_der hu hh)
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hh.ne') hu.ne')) hb
  rw [inv_div] at hs
  refine ⟨g,hv,hp,hs,?_⟩
  rw [← hv] at hu hh
  have hd := (PK77.Move.gap_der (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hw,hp.continuousAt.eventually (lt_mem_nhds hu),hd.eventually (lt_mem_nhds hh)] with z h1 h2 h3
  refine ⟨h2,?_⟩
  have ha : z-Real.log (g z) = Real.log (gap (g z))/m := by unfold base at h1; linarith only [h1]
  rw [kAt,ha,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (show 0 < gap (g z) from h3)]

theorem turns (ht : Good F) : Pair a b turnRate Turns F := by
  have hl : det (a F) ≠ 0 := by linarith only [(a_lower ht).1]
  have hr : det (b F) ≠ 0 := by linarith only [b_upper ht]
  obtain ⟨v,hv,cv,dv,pv⟩ := turn_branch (pos_a ht) ht.turns.lo hl
  obtain ⟨w,hw,cw,dw,pw⟩ := turn_branch (pos_b ht) ht.turns.hi hr
  have ha : v F < w F := by rw [hv,hw]; exact ht.turns.order
  have hs : ∀ᶠ z in 𝓝 F, a z = v z ∧ b z = w z ∧ Turns z (a z) (b z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha] with z h1 h2 h3
    have hc : Turns z (v z) (w z) := ⟨h1.1,h3,h1.2,h2.2⟩
    have h5 : a z = v z := congrArg Prod.fst hc.eq
    have h6 : b z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : a =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : b =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩

end
end Early77.Locate

/-! # Differentiability and openness of the earlier peak charts -/
namespace Early77.Good
noncomputable section
open Quartic77.Fixed Set Filter
open scoped Topology
open PK77.Move (gap det)
set_option autoImplicit false
variable {F : ℝ} (ht : Good F)
include ht

theorem a_smooth : ContDiffAt ℝ 2 a F := (Locate.turns ht).first
theorem a_der : HasDerivAt a (turnRate (a F)) F := (Locate.turns ht).d1

theorem b_smooth : ContDiffAt ℝ 2 b F := (Locate.turns ht).second
theorem b_der : HasDerivAt b (turnRate (b F)) F := (Locate.turns ht).d2

theorem l_smooth : ContDiffAt ℝ 2 l F := (Locate.walls ht).first
theorem l_der : HasDerivAt l (wallRate (l F)) F := (Locate.walls ht).d1

theorem r_smooth : ContDiffAt ℝ 2 r F := (Locate.walls ht).second
theorem r_der : HasDerivAt r (wallRate (r F)) F := (Locate.walls ht).d2

theorem eventually : ∀ᶠ t in 𝓝 F, Good t := by
  have ca := ht.a_der.continuousAt
  have cb := ht.b_der.continuousAt
  have cl := ht.l_der.continuousAt
  have cr := ht.r_der.continuousAt
  have cz : ContinuousAt Z F := (Late77.Wall.qd (l F)).continuousAt.comp cl
  have cy : ContinuousAt Y F := (Late77.Wall.qd (r F)).continuousAt.comp cr
  filter_upwards [(Locate.turns ht).near,(Locate.walls ht).near,
    ca.eventually (lt_mem_nhds ht.small),ca.eventually_lt cz ht.lower,
    cz.eventually (gt_mem_nhds ht.zl),cy.eventually (lt_mem_nhds ht.yr),cy.eventually_lt cb ht.upper,
    cl.eventually (Ioo_mem_nhds ht.left.1 ht.left.2),cr.eventually (Ioo_mem_nhds ht.right.1 ht.right.2),
    cb.eventually (Ioo_mem_nhds ht.crest.1 ht.crest.2)] with v ha hc hs hl hz hy hu hv hr hb
  exact ⟨ha,hc,hs,hl,hz,hy,hu,hv,hr,hb⟩

theorem b_gap : |deriv b F| ≤ 10^5*(A-b F) := by
  have hp := sub_pos.mpr ht.crest.2
  have he : 1 ≤ |det (b F)| := by linarith only [Locate.b_upper ht,neg_le_abs (det (b F))]
  have hm : Chart.m * q ≤ 10^5 :=
    (mul_le_mul Chart.m_bounds.2.le Peak77.q_bounds.2.le Peak77.Coords.q_pos.le (by norm_num)).trans
      (by norm_num)
  have hh := mul_le_mul hm (ht.crest.2.trans Locate.crest.2).le (Locate.pos_b ht).le (by norm_num)
  rw [ht.b_der.deriv,turnRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos (Locate.pos_gap ht.crest.2),abs_of_pos (Locate.pos_b ht),
    div_le_iff₀ (lt_of_lt_of_le zero_lt_one he),Locate.gap_eq]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_left he hp.le]

theorem b_bound : |deriv b F| ≤ 1/10^95 := by linarith only [ht.b_gap,ht.crest.1]

theorem a_bound : |deriv a F| ≤ 2 := by
  have ha := Locate.a_lower ht
  have hi := Locate.pos_gap (ht.turns.order.trans ht.crest.2)
  have hp : 0 < det (a F) := lt_of_lt_of_le zero_lt_one ha.1
  rw [ht.a_der.deriv,turnRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hi,abs_of_pos (Locate.pos_a ht),abs_of_pos hp,div_le_iff₀ hp]
  exact (mul_le_of_le_one_right (mul_pos Chart.m_pos hi).le
    (by linarith only [ht.lower,ht.zl])).trans ha.2

theorem l_bound : |deriv l F| ≤ 2 := by
  have ha := Locate.l_upper ht
  have hi : K (l F) < 0 := ht.contacts.left.2
  have hq : 0 < Q (l F) := ht.contacts.left.1
  have hp : PK77.den (l F) < 0 := by linarith only [ha.1]
  rw [ht.l_der.deriv,wallRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hq,abs_of_neg hi,abs_of_neg hp,div_le_iff₀ (neg_pos.mpr hp)]
  have hs : Q (l F) ≤ 1 := (Locate.ql (Ioo_subset_Icc_self ht.left)).2.le
  linarith only [ha.2,mul_le_mul_of_nonneg_left hs (mul_nonneg Chart.m_pos.le (neg_nonneg.mpr hi.le))]

theorem r_bound : |deriv r F| ≤ 1/10^80 := by
  have ha := Locate.r_lower ht
  have hi : K (r F) < 0 := ht.contacts.right.2
  have hq : 0 < Q (r F) := ht.contacts.right.1
  have hp : 0 < PK77.den (r F) := lt_of_lt_of_le zero_lt_one ha
  rw [ht.r_der.deriv,wallRate,abs_div,abs_mul,abs_mul,abs_of_pos Chart.m_pos,
    abs_of_pos hq,abs_of_neg hi,abs_of_pos hp,div_le_iff₀ hp]
  have hh := mul_le_mul Chart.m_bounds.2.le (Locate.qr (Ioo_subset_Icc_self ht.right)).2.le hq.le (by norm_num)
  have hu := mul_le_mul hh (Locate.kr (Ioo_subset_Icc_self ht.right)).2 (neg_nonneg.mpr hi.le) (by norm_num)
  linarith only [hu,ha]

end
end Early77.Good
