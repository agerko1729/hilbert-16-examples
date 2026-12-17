import Quartic77.Macro.PackStatic
import Quartic77.Macro.TurnContact

/-! # Bounds for the moving contacts and the turning height -/
namespace Low77.Cert
open Turn Fine Set
set_option autoImplicit false
abbrev Box := Dyadic.Box
def base : ℤ := 10^80
def rad (v : Bool) : ℤ := if v then 0 else 10^54
def eps (v : Bool) : ℤ := if v then 10^5 else 10^55
structure Place where
  left : ℤ
  right : ℤ
  radius : ℤ
def single (x : ℤ) := intI x x base
def Place.Rbox (b : Place) (v : Bool) := intI (b.right-rad v) (b.right+rad v) base
def Place.Lbox (b : Place) (v : Bool) := intI (b.left-eps v) (b.left+eps v) base
def Place.Cbox (b : Place) (v : Bool) := intI (b.radius-eps v) (b.radius+eps v) base
noncomputable def toR (x : ℤ) : ℝ := x/(base:ℝ)
theorem base_pos : 0 < base := by unfold base; positivity
theorem singleF (x : ℤ) : Fit (single x) (toR x) := intF _ _ _ base_pos ⟨le_rfl,le_rfl⟩

def power (u : Box) : List Bool → Box
  | [] => u
  | i::ns =>
    let p := power u ns
    if i then (p.mul p).mul u else p.mul p

theorem powerF {u : Box} {t : ℝ} (h : Fit u t) (ns : List Bool) :
    Fit (power u ns) (t^Packed.expNum ns) := by
  induction ns with
  | nil => simpa only [power,Packed.expNum,pow_one] using h
  | cons i ns ih =>
    cases i
    · simpa only [Packed.expNum,power,Bool.false_eq_true,if_false,pow_add] using ih.mul ih
    · simpa only [Packed.expNum,power,if_true,pow_add,pow_one] using (ih.mul ih).mul h

def atK (right u : Box) := (KI right).mul (power (divI (QI right) u) Packed.n2789)
def crest (u : Box) := subI (qI.mul u) (subI qI (numI 1))

variable {F x y : ℝ} {Y X : Box}

theorem atKF (h : Fit Y (Low77.x true F)) (g : Fit X x) (hp : 0 < X.lo) :
    Fit (atK Y X) (kAt F x) := by
  have hu := powerF ((QF h).div g hp) Packed.n2789
  rw [Packed.e2789] at hu
  exact (KF h).mul hu

theorem crestF (h : Fit X x) : Fit (crest X) (C true*x-(C true-1)) :=
  (qF.mul h).sub (qF.sub oneF)

theorem le_box (h : Fit X x) (k : Fit Y y) (he : X.hi ≤ Y.lo) : x ≤ y :=
  le_of_mul_le_mul_left (h.2.trans ((Int.cast_le.mpr he).trans k.1)) Dyadic.S_pos

def Locate (a : Place) (v : Bool) : Prop :=
  let u := single (a.left-eps v)
  let w := single (a.left+eps v)
  let l := single (a.radius-eps v)
  let r := single (a.radius+eps v)
  let t := a.Rbox v
  u.hi < 0 ∧ 0 < (QI u).lo ∧ 0 < (QI w).lo ∧ 0 < l.lo ∧ 0 < r.lo ∧
    (KI u).hi ≤ (atK t (QI u)).lo ∧ (atK t (QI w)).hi ≤ (KI w).lo ∧
    (crest l).hi ≤ (atK t l).lo ∧ (atK t r).hi ≤ (crest r).lo
  deriving Decidable

structure Location (a : Place) (v : Bool) (F : ℝ) : Prop where
  left : Fit (a.Lbox v) (Low77.x false F)
  right : Fit (a.Rbox v) (Low77.x true F)
  rad : Fit (a.Cbox v) (Turn.R F)

theorem Locate.loc {a : Place} {v : Bool} (h : Locate a v) (hg : Good F)
    (ht : Fit (a.Rbox v) (Low77.x true F)) : Location a v F := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hu,hw,hl,hr⟩ := h
  have hi := singleF (a.left-eps v)
  have hj := singleF (a.left+eps v)
  have hv : toR (a.left-eps v) < 0 := by
    have ht' := hi.neg.pos (neg_pos.mpr h₁)
    exact neg_pos.mp ht'
  have hm := left_low hg hv (le_box (KF hi) (atKF ht (QF hi) h₂) hu)
  have hp := left_high hg ((QF hj).pos h₃) (le_box (atKF ht (QF hj) h₃) (KF hj) hw)
  have hq := singleF (a.radius-eps v)
  have hk := singleF (a.radius+eps v)
  have hm' := turn_low hg (le_box (crestF hq) (atKF ht hq h₄) hl)
  have hp' := turn_high hg (hk.pos h₅) (le_box (atKF ht hk h₅) (crestF hk) hr)
  exact ⟨intF _ _ _ base_pos ⟨hm,hp⟩,ht,intF _ _ _ base_pos ⟨hm',hp'⟩⟩

end Low77.Cert
