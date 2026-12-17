import Quartic77.Macro.PackBatch
import Quartic77.Macro.CertBox

/-! # Attaching arc quadrature to the contact and crest enclosures -/
namespace Low77.Cert
open Turn Fine Set
open Packed.Data (Sample width)
set_option autoImplicit false

def arcBox (u : Box) (r : Box) := subI (numI 1) (divI (QI u) r)
def near (z : ℤ) (v : Bool) := intI (z-width v/2) (z+width v/2) Packed.S

def ChartOK (j : Sample) (b : Place) (v : Bool) : Prop :=
  let l := b.Lbox v
  let r := b.Rbox v
  let s := b.Cbox v
  (XI true l).hi < 0 ∧ (XI false l).hi < 0 ∧ (QI r).hi ≤ (QI l).lo ∧ 0 < s.lo ∧
    Dyadic.sqrtOK (arcBox l s) (near (-j.start) v) ∧
    Dyadic.sqrtOK (arcBox r s) (near j.stop v) ∧
    Packed.encloses (near (-j.start) v).neg j.start (width v) ∧
    Packed.encloses (near j.stop v) j.stop (width v) ∧
    Packed.encloses (QI r) j.q (width v) ∧
    Packed.encloses (KI r) j.k (width v) ∧
    Packed.encloses s j.r (width v)
  deriving Decidable

variable {j : Sample} {b : Place} {v : Bool} {F : ℝ}

theorem ChartOK.regular (h : ChartOK j b v) (he : Location b v F)
    (hg : Good F) (hx : x true F ∈ region) : Regular F := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h
  have hl := neg_pos.mp ((XF true he.left).neg.pos (neg_pos.mpr h₁))
  have hm := neg_pos.mp ((XF false he.left).neg.pos (neg_pos.mpr h₂))
  have hn := le_box (QF he.right) (QF he.left) h₃
  obtain ⟨⟨ql,qu⟩,⟨kl,_⟩,hu,hw⟩ := wall_range hx
  have hs : Span F := ⟨hg,hl.le,hu,by
    intro i
    cases i
    · exact hm
    · change X false (x true F) < 0
      linarith only [hw], hn⟩
  have hf := (height_range hx).1
  rw [hg.height true] at hf
  have hq : 40/100 ≤ Qj F true := le_trans (by norm_num) ql
  have hq' : Qj F true ≤ 91/100 := qu.trans (by norm_num)
  have hk : 40/100 ≤ Kj F true := le_trans (by norm_num) kl
  exact ⟨⟨hs,hq,hq',hk,by linarith only [hf]⟩,hw.trans_eq (by ring)⟩

theorem ChartOK.fit (h : ChartOK j b v) (he : Location b v F) : (j.inputs v).Fit F := by
  obtain ⟨_,_,_,hp,hm,hn,hh,hj,hq,hk,hr⟩ := h
  have hy₁ := (oneF.sub ((QF he.left).div he.rad hp)).sqrt _ hm
  have hy₂ := (oneF.sub ((QF he.right).div he.rad hp)).sqrt _ hn
  exact ⟨fun _ _ => Packed.encloses_fit hy₁.neg hh,fun _ _ => Packed.encloses_fit hy₂ hj,
    fun _ => ⟨Packed.encloses_fit he.rad hr,Packed.encloses_fit (QF he.right) hq,
      Packed.encloses_fit (KF he.right) hk⟩⟩

def arcOut (j : Sample) (v : Bool) :=
  intI (j.value v-Packed.Data.tol v) (j.value v+Packed.Data.tol v) Packed.S

theorem score_box {a : Packed.Box} {z t : ℤ} {f : ℝ} (h : a.Fit f) (k : Packed.score a z t) :
    Fit (intI (z-t) (z+t) Packed.S) f := by
  apply intF _ _ _ Packed.Model.Sp
  have hh := abs_le.mp (h.read k)
  rw [Int.cast_add,Int.cast_sub,add_div,sub_div]
  unfold Packed.value at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem ChartOK.arc (h : ChartOK j b v) (he : Location b v F) (hg : Regular F) (hp : j.done v) :
    Fit (arcOut j v) (Turn.arc v F) := by
  obtain ⟨p,hp⟩ := hp
  exact score_box (Packed.result_fit hg Packed.Data.w_fit (h.fit he) p v) hp

end Low77.Cert
