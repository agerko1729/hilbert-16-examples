import Quartic77.Macro.CertBox
import Quartic77.Macro.TurnFractions
import Quartic77.Macro.TurnLog

/-! # A regular wall primitive, avoiding the logarithm of a small distance -/
namespace Low77.Cert
open Turn Fine Fractions Fractions.High
set_option autoImplicit false
local notation "m" => Quartic77.Fixed.Chart.m

noncomputable def smooth (x : ℝ) := Fractions.regular x + (sr-sl)*Real.log (epX true-x) -
  m*sl*Real.log (Q x)

theorem cut_smooth {F : ℝ} (h : Good F) : diff cut F = diff smooth F := by
  have h₁ := (distances (h.pos true).2).1
  have h₂ := (distances (h.pos true).2).2
  have h₃ := (distances (h.pos false).2).2
  have ha := Quartic77.Fixed.Dyadic.Contact.a_pos
  have hF : F = Real.log (Q (x true F)) + Real.log (K (x true F))/m := (h.height true).symm
  rw [K_split,Real.log_mul (mul_pos ha h₁).ne' h₂.ne',Real.log_mul ha.ne' h₁.ne'] at hF
  rw [cut_eq h]
  unfold alpha offset cross diff smooth
  rw [Real.log_mul (mul_pos ha h₁).ne' h₃.ne',Real.log_mul ha.ne' h₁.ne']
  have hm := Quartic77.Fixed.Chart.m_pos
  field_simp at hF
  linear_combination (sr-sl)*hF

def logRad (v : Bool) : ℤ := if v then 10^24 else 10^59

def logBox (x : ℤ) (v : Bool) := intI (x-logRad v) (x+logRad v) base
def valid (u : Box) (x : ℤ) (v : Bool) :=
  Turn.LogOK u.lo u.hi Dyadic.S (x-logRad v) (x+logRad v) base
  deriving Decidable

variable {u : Box} {k : ℤ} {v : Bool} {s : ℝ}
theorem valid.fit (h : valid u k v) (hu : Fit u s) : Fit (logBox k v) (Real.log s) := by
  have hd : (u.lo:ℝ)/Dyadic.S ≤ s ∧ s ≤ (u.hi:ℝ)/Dyadic.S := by
    rw [div_le_iff₀ Dyadic.S_pos,le_div_iff₀ Dyadic.S_pos,mul_comm s]
    exact hu
  exact intF _ _ _ base_pos (Turn.LogOK.bounds h hd)

structure Logs where
  q : ℤ
  l : ℤ
  r : ℤ
  k : ℤ

def Logs.OK (u : Box) (b : Logs) (v : Bool) : Prop :=
  0 < (QI u).lo ∧ valid (QI u) b.q v ∧ valid (rootI.add u) b.l v ∧
    valid (subI rootI u) b.r v ∧ valid (subI xpI u) b.k v
  deriving Decidable

def smoothI (u : Box) (b : Logs) (v : Bool) : Box :=
  let z := logBox b.q v
  let h := ((y4I.mul u).add (divI ((l0I.mul u).add l1I) (QI u))).add (l2I.mul z)
  let g := h.add (l3I.mul (subI (logBox b.l v) (logBox b.r v)))
  subI (g.add ((subI srI slI).mul (logBox b.k v))) ((mI.mul slI).mul z)

theorem Logs.fit {b : Logs} (h : Logs.OK u b v) (hu : Fit u s) :
    Fit (smoothI u b v) (smooth s) := by
  obtain ⟨hp,hq,hl,hr,hk⟩ := h
  have hz := hq.fit (QF hu)
  have ha := (((y4F.mul hu).add (((l0F.mul hu).add l1F).div (QF hu) hp)).add (l2F.mul hz))
  have hb := ha.add (l3F.mul ((hl.fit (rootF.add hu)).sub (hr.fit (rootF.sub hu))))
  have hc := (srF.sub slF).mul (hk.fit ((EF true).sub hu))
  exact (hb.add hc).sub ((mF.mul slF).mul hz)

structure Wall where
  left : Logs
  right : Logs

def Wall.cutI (w : Wall) (b : Place) (v : Bool) :=
  subI (smoothI (b.Rbox v) w.right v) (smoothI (b.Lbox v) w.left v)
def Wall.ok (w : Wall) (b : Place) (v : Bool) :=
  Logs.OK (b.Rbox v) w.right v ∧ Logs.OK (b.Lbox v) w.left v
  deriving Decidable
theorem Wall.cutF {w : Wall} {b : Place} {F : ℝ} (h : w.ok b v)
    (hL : Location b v F) (hg : Good F) : Fit (w.cutI b v) (diff cut F) := by
  rw [cut_smooth hg]
  exact (Logs.fit h.1 hL.right).sub (Logs.fit h.2 hL.left)
end Low77.Cert
