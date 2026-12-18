import Quartic77.Macro.CertLeg
import Quartic77.Macro.CertCut
import Quartic77.Macro.TurnSigns

/-! # From the computed integral bounds to a genuine signed window -/
namespace Low77.Cert
open Turn Fine Set
open Quartic77.Fixed.Dyadic.Contact (height)
open Packed.Data (Sample)
open Packed (LegData)
set_option autoImplicit false

noncomputable def Place.center (b : Place) := toR b.right
noncomputable def Place.height (b : Place) := Quartic77.Fixed.Dyadic.Contact.height b.center
noncomputable def direction (b : Bool) : ℝ := if b then 1 else -1

def headI (b : Place) := subI (divI gI (QI (b.Lbox false))) (divI gI (QI (b.Rbox false)))
def valueI (j : Sample) (b : Place) (w : Wall) (a : LegData) :=
  (subI ((w.cutI b true).add (sideI b)) (legOut a)).add (arcOut j true)
def slopeI (j : Sample) (b : Place) (w : Wall) (sg : Bool) :=
  let y := ((w.cutI b false).add (headI b)).add (arcOut j false)
  if sg then y else y.neg

def Small (v : Box) : Prop :=
  (-8)*Dyadic.S ≤ v.lo*10^36 ∧ v.hi*10^36 ≤ 8*Dyadic.S deriving Decidable
def Large (v : Box) : Prop := Dyadic.S ≤ v.lo*10^10 deriving Decidable

def Place.inside (b : Place) : Prop :=
  127*base ≤ b.right*1000 ∧ b.right*1000 ≤ 670*base deriving Decidable

structure Ready (j : Sample) (b : Place) (w : Wall) (a : LegData) (sg : Bool) : Prop where
  inside : b.inside
  lc : Locate b true
  ls : Locate b false
  ac : ChartOK j b true
  as' : ChartOK j b false
  wc : w.ok b true
  ws : w.ok b false
  leg : LegOK a b
  value : Small (valueI j b w a)
  slope : Large (slopeI j b w sg)

noncomputable section
variable {j : Sample} {b : Place} {w : Wall} {a : LegData} {sg : Bool} {u F : ℝ}
theorem Place.bound (h : b.inside) : 127/1000 ≤ b.center ∧ b.center ≤ 670/1000 := by
  have h₁ : (127:ℝ)*base ≤ (b.right:ℝ)*1000 := by exact_mod_cast h.1
  have h₂ : (b.right:ℝ)*1000 ≤ (670:ℝ)*base := by exact_mod_cast h.2
  have hp : (0:ℝ) < base := Int.cast_pos.mpr base_pos
  exact ⟨(div_le_div_iff₀ (by norm_num) hp).mpr h₁,
    (div_le_div_iff₀ hp (by norm_num)).mpr h₂⟩

theorem Place.mem (h : b.inside) : b.center ∈ region :=
  ⟨le_trans (by norm_num) (Place.bound h).1,(Place.bound h).2.trans (by norm_num)⟩

theorem center_contact (h : b.inside) : Good b.height ∧ Fit (b.Rbox true) (x true b.height) ∧
    x true b.height ∈ region := by
  obtain ⟨hg,hr⟩ := contact (Place.mem h)
  change x true b.height = b.center at hr
  rw [hr]
  refine ⟨hg,?_,Place.mem h⟩
  simpa only [Place.Rbox,rad,if_true,sub_zero,add_zero,single,Place.center] using singleF b.right

theorem near_contact (h : b.inside) (ht : F ∈ within b.height) :
    Good F ∧ Fit (b.Rbox false) (x true F) ∧ x true F ∈ region := by
  let u := toR (b.right-rad false)
  let v := toR (b.right+rad false)
  have hu : u = b.center - 10*margin := by
    simp only [u,toR,Place.center,rad,Bool.false_eq_true,if_false,Int.cast_sub,
      Int.cast_pow,Int.cast_ofNat,base,margin]
    ring
  have hv : v = b.center + 10*margin := by
    simp only [v,toR,Place.center,rad,Bool.false_eq_true,if_false,Int.cast_add,
      Int.cast_pow,Int.cast_ofNat,base,margin]
    ring
  have hs := Place.bound h
  have hl : u ∈ region := by rw [hu]; unfold margin; constructor <;> linarith only [hs.1,hs.2]
  have hr : v ∈ region := by rw [hv]; unfold margin; constructor <;> linarith only [hs.1,hs.2]
  have o₁ : u ≤ b.center := by linarith only [hu,margin_pos]
  have o₂ : b.center ≤ v := by linarith only [hv,margin_pos]
  have h₁ := rate hl (Place.mem h) o₁
  have h₂ := rate (Place.mem h) hr o₂
  change height b.center - margin ≤ F ∧ F ≤ height b.center + margin at ht
  obtain ⟨hg,ha,hb⟩ := between hl hr (o₁.trans o₂) (F:=F) ⟨by linarith only [ht.1,h₂,hv],
    by linarith only [ht.2,h₁,hu]⟩
  exact ⟨hg,intF _ _ _ base_pos ⟨ha,hb⟩,hl.1.trans ha,hb.trans hr.2⟩

theorem Ready.probe (h : Ready j b w a sg) (ha : Packed.legOK Packed.Data.wall a)
    (hc : j.done true) (hs : j.done false) : Probe b.height (direction sg) := by
  have hb (F : ℝ) (ht : F ∈ within b.height) : Regular F ∧ Location b false F := by
    obtain ⟨hg,h₁,h₂⟩ := near_contact h.inside ht
    have hh := h.ls.loc hg h₁
    exact ⟨h.as'.regular hh hg h₂,hh⟩
  refine ⟨by cases sg <;> simp [direction],fun F ht => (hb F ht).1,?_,?_⟩
  · obtain ⟨hg,h₁,h₂⟩ := center_contact h.inside
    have hm := h.lc.loc hg h₁
    have hr := h.ac.regular hm hg h₂
    have ht : Fit (valueI j b w a) (testV b.height) :=
      ((((Wall.cutF h.wc hm hg).add (h.leg.side hm)).sub (h.leg.value hm ha)).add (h.ac.arc hm hr hc))
    have h₃ := ht.range (-8) 8 (10^36) ⟨by positivity,h.value⟩
    have h₄ := abs_le.mp hr.testV
    push_cast at h₃
    rw [abs_le]
    constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]
  · intro F ht
    obtain ⟨hr,hm⟩ := hb F ht
    have h₁ := Wall.cutF h.ws hm hr.high.span.good
    have h₂ := (gF.div (QF hm.left) h.ws.2.1).sub (gF.div (QF hm.right) h.ws.1.1)
    have hh := (h₁.add h₂).add (h.as'.arc hm hr hs)
    have hp : Fit (slopeI j b w sg) (direction sg*testS F) := by
      cases sg
      · rw [direction,if_neg Bool.false_ne_true,neg_one_mul]
        exact hh.neg
      · rw [direction,if_pos rfl,one_mul]
        exact hh
    have hw : (Dyadic.S:ℝ) ≤ (slopeI j b w sg).lo * (10:ℝ)^10 := by
      exact_mod_cast h.slope
    apply le_of_mul_le_mul_left _ Dyadic.S_pos
    linarith only [hp.1,hw]

end
end Low77.Cert
