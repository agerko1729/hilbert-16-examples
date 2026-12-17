import Quartic77.Macro.PackWallData
import Quartic77.Macro.CertArc

namespace Low77.Cert
open Turn Fine
open Packed.Data (width tol)
open Packed (LegData)
set_option autoImplicit false

def denI (x : Box) := (aI.mul (subI xpI x)).mul (sqI (QI x))
def legOut (w : LegData) := intI (w.answer-tol true) (w.answer+tol true) Packed.S
def sideI (b : Place) :=
  let v := b.Rbox true
  divI (coreI v) ((QI v).mul (KI v))

def LegOK (a : LegData) (b : Place) : Prop :=
  let u := b.Lbox true
  let v := b.Rbox true
  0 < (QI u).lo ∧ 0 < (denI u).lo ∧ 0 < ((QI v).mul (KI v)).lo ∧
  Packed.encloses (subI u xmI) a.len (width true) ∧
  Packed.encloses (QI u) a.q (width true) ∧
  Packed.encloses (divI (numI 1) (QI u)) a.iq (width true) ∧
  Packed.encloses (divI (numI 1) (denI u)) a.scale (width true)
  deriving Decidable

variable {a : LegData} {b : Place} {F : ℝ}

theorem LegOK.fit (hl : LegOK a b) (h : Location b true F) (t : ℝ) : a.Fit t F := by
  obtain ⟨hu,hv,_,ha,hb,hc,hd⟩ := hl
  have hh := QF h.left
  have hp := (aF.mul ((EF true).sub h.left)).mul hh.sq
  exact ⟨Packed.encloses_fit (h.left.sub (EF false)) ha,Packed.encloses_fit hh hb,
    Packed.encloses_fit (oneF.div hh hu) hc, Packed.encloses_fit (oneF.div hp hv) hd⟩

theorem LegOK.side (hl : LegOK a b) (h : Location b true F) : Fit (sideI b) (Turn.side F) :=
  (coreF h.right).div ((QF h.right).mul (KF h.right)) hl.2.2.1

theorem LegOK.value (hl : LegOK a b) (h : Location b true F)
    (hA : Packed.legOK Packed.Data.wall a) : Fit (legOut a) (∫ t in (0:ℝ)..1, Turn.leg F t) :=
  score_box (Packed.legOut_fit Packed.Data.wallFit (hl.fit h)) hA

end Low77.Cert
