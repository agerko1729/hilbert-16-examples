import Quartic77.Upper.Chord.ArcScore

/-! # Heights and wall contacts at the subdivision points -/
namespace Low77.Arc
open Set Exact Quartic77.Fixed
open Low77.Arc.Data (edge)
open Quartic77.Fixed.Dyadic.Contact (xi height)
local notation "D" => _root_.Dyadic.S

structure Mark where
  logQ : ℤ
  logK : ℤ

def logCheck (z : _root_.Dyadic.Box) (k : ℤ) :=
  Turn.LogOK z.lo z.hi D (k-1) (k+1) (10^10)
  deriving Decidable

def Mark.center (m : Mark) : ℤ := 2789*m.logQ + m.logK

def Mark.ok (m : Mark) (t : ℤ) : Prop :=
  let e := Fine.intI t t (2^22)
  0 ≤ t ∧ logCheck (Fine.QI e) m.logQ ∧ logCheck (Fine.KI e) m.logK ∧
    -8*2789*10^9 ≤ m.center-2790 ∧ m.center+2790 ≤ -87*2789*10^7
  deriving Decidable

def gridOK (t u l r : ℤ) (m n o a : Mark) : Prop :=
  t < u ∧ u ≤ l ∧ l < r ∧ m.ok t ∧ n.ok u ∧ o.ok l ∧ a.ok r ∧
    o.center-a.center + 4*2790 ≤ m.center-n.center
  deriving Decidable

noncomputable section
variable {m n o a : Mark} {t u l r : ℤ}
def ht (t : ℤ) := height (edge t)

theorem T_lower : -(86/1000:ℝ) ≤ Chart.T := by
  have he := Bounds.intF 1 5 1000 (x:=xi) (by norm_num) (by
    have e := Quartic77.Fixed.Dyadic.ChordForm.xi_range
    push_cast;constructor <;>linarith only [e.1,e.2])
  have hq := (Bounds.QF he).range 919 920 1000 (by decide +kernel)
  have ha := (Turn.LogOK.bounds (u:= -85) (v:=0) (m:=1000) (by decide +kernel) hq).1
  have hb := (Turn.LogOK.bounds (l:=1) (r:=1) (n:=10) (u:= -25) (v:=0) (m:=10)
    (by decide +kernel) (x:=1/10) (by norm_num)).1
  have hc := Real.log_le_log (show (0:ℝ)<1/10 by norm_num) Quartic77.Fixed.Dyadic.Contact.xi_K.1
  rw [←Quartic77.Fixed.Dyadic.Contact.xi_height,Chart.m_eq]
  push_cast at ha hb
  linarith only [ha,hb,hc]

theorem foot : g4 ∈ middle ∧ top ∈ middle := by
  have h : g4 ≤ top := by unfold top; linarith only [g4_right,T_lower]
  exact ⟨⟨le_rfl,h⟩,⟨h,le_rfl⟩⟩

theorem log_valid {z : _root_.Dyadic.Box} {k : ℤ} {s : ℝ}
    (h : logCheck z k) (e : Fine.Fit z s) :
    0 < s ∧ |10^10*Real.log s-k| ≤ 1 := by
  have a := e.range z.lo z.hi D ⟨h.2.1,le_rfl,le_rfl⟩
  have b := Turn.LogOK.bounds h a
  have hp : 0 < s := (div_pos (Int.cast_pos.mpr h.1) (Int.cast_pos.mpr h.2.1)).trans_le a.1
  push_cast at b
  exact ⟨hp,abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩⟩

structure Reached (t : ℤ) : Prop where
  mem : ht t ∈ middle
  point : x true (ht t) = edge t

theorem Mark.reached (h : m.ok t) : Reached t ∧ |2789*10^10*ht t-m.center| ≤ 2790 := by
  have he : Fine.Fit (Fine.intI t t (2^22)) (edge t) := by
    apply Fine.intF _ _ _ (by norm_num)
    norm_num [edge]
  have hq := log_valid h.2.1 (Fine.QF he)
  have hk := log_valid h.2.2.1 (Fine.KF he)
  have hv : |2789*10^10*ht t-m.center| ≤ 2790 := by
    change |2789*10^10*(Real.log (Q (edge t))+Real.log (K (edge t))/Chart.m)-m.center| ≤ _
    rw [Chart.m_eq,abs_le]
    unfold Mark.center
    push_cast
    constructor <;> linarith only [(abs_le.mp hq.2).1,(abs_le.mp hq.2).2,
      (abs_le.mp hk.2).1,(abs_le.mp hk.2).2]
  have hf : ht t ∈ middle := by
    have hl : (-8*2789*10^9:ℝ) ≤ m.center-2790 := by exact_mod_cast h.2.2.2.1
    have hr : (m.center:ℝ)+2790 ≤ -87*2789*10^7 := by exact_mod_cast h.2.2.2.2
    unfold middle top
    constructor <;>linarith only [hl,hr,(abs_le.mp hv).1,(abs_le.mp hv).2,T_lower,g4_right]
  have g := middle_good hf
  have hp := (g.contacts.roots ⟨hq.1,hk.1⟩).mp (by rw [sub_sub_cancel];rfl)
  have hp' : 0 ≤ edge t := div_nonneg (by exact_mod_cast h.1) (by positivity)
  exact ⟨⟨hf,(hp.resolve_left (by linarith only [g.left,hp'])).symm⟩,hv⟩

structure Grid (t u l r : ℤ) : Prop where
  width : t < u
  order : u ≤ l
  endpt : l < r
  A : Reached t
  B : Reached u
  C : Reached l
  D' : Reached r
  span : ht l-ht r ≤ ht t-ht u

theorem Grid.checked (h : gridOK t u l r m n o a) : Grid t u l r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  obtain ⟨e₁,f₁⟩ := Mark.reached h₄
  obtain ⟨e₂,f₂⟩ := Mark.reached h₅
  obtain ⟨e₃,f₃⟩ := Mark.reached h₆
  obtain ⟨e₄,f₄⟩ := Mark.reached h₇
  have hr : (o.center:ℝ)-a.center + 4*2790 ≤ m.center-n.center := by exact_mod_cast h₈
  exact ⟨h₁,h₂,h₃,e₁,e₂,e₃,e₄,by
    linarith only [(abs_le.mp f₁).1,(abs_le.mp f₂).2,(abs_le.mp f₃).2,(abs_le.mp f₄).1,hr]⟩

end
end Low77.Arc
