import Quartic77.Upper.Exterior.Divided
import Quartic77.Exterior.PKProbeHeight

/-! # Brackets for the two tangencies on the exterior wall -/
namespace Lower77.Marks
open Quartic77.Fixed Set Quartic77.Fixed.Dyadic
open _root_.Dyadic (Box)
open Fine77
open PK77 (den)
set_option autoImplicit false
set_option maxRecDepth 16384

def lower (j : Bool) : ℤ := if j then 9329502124173133144740 else -1246888548899855047006
noncomputable def lo (j : Bool) : ℝ := lower j/10^22
noncomputable def hi (j : Bool) : ℝ := lo j+1/10^22

def KI (x : Box) := subI (k0I.add (((numI 2).mul bI).mul x)) (aI.mul (sqI x))
def DI (x : Box) := ((QI x).mul (KdI x)).add ((mI.mul (KI x)).mul (QdI x))
def pt (t : ℤ) := intI t t (10^22)
def fits (a b : ℤ) :=
    0 < (QI (pt a)).lo ∧ 0 < (QI (pt b)).lo ∧ (KI (pt a)).hi < 0 ∧ (KI (pt b)).hi < 0 ∧
    (DI (pt a)).hi < 0 ∧ 0 < (DI (pt b)).lo
    deriving Decidable

variable {x : Box} {u : ℝ}
theorem KF (hx : Fit x u) : Fit (KI x) (K u) := by
  rw [Low77.K_eq]
  exact (k0F.add ((twoF.mul bF).mul hx)).sub (aF.mul hx.sq)

theorem DF (hx : Fit x u) : Fit (DI x) (den u) :=
  ((QF hx).mul (KdF hx)).add ((mF.mul (KF hx)).mul (QdF hx))

theorem pos (h : Fit x u) (hp : 0 < x.lo) : 0 < u :=
  pos_of_mul_pos_right ((Int.cast_pos.mpr hp).trans_le h.1) _root_.Dyadic.S_pos.le
theorem neg (h : Fit x u) (hp : x.hi < 0) : u < 0 :=
  neg_of_mul_neg_right (h.2.trans_lt (show (x.hi:ℝ)<0 by exact_mod_cast hp)) _root_.Dyadic.S_pos.le

theorem properties (j : Bool) :
    0<Q (lo j) ∧ 0<Q (hi j) ∧ K (lo j)<0 ∧ K (hi j)<0 ∧ den (lo j)<0 ∧ 0<den (hi j) := by
  have ha : Fit (pt (lower j)) (lo j) := by
    apply intF _ _ _ (by norm_num)
    simp only [Int.cast_pow,Int.cast_ofNat,lo,le_refl,and_self]
  have hb : Fit (pt (lower j+1)) (hi j) := by
    apply intF _ _ _ (by norm_num)
    simp only [Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_one,hi,lo,add_div,le_refl,and_self]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ : fits (lower j) (lower j+1) := by cases j <;> decide +kernel
  exact ⟨pos (QF ha) h₁,pos (QF hb) h₂,neg (KF ha) h₃,neg (KF hb) h₄,neg (DF ha) h₅,pos (DF hb) h₆⟩
end Lower77.Marks

namespace Peak77.Nominal
open Quartic77.Fixed.Dyadic Set
set_option autoImplicit false

structure Positive (F l r : ℝ) : Prop where
  order : l < r
  pos : 0 < l
  left : 0 < Q l ∧ Kcut l < 0
  right : 0 < Q r ∧ Kcut r < 0
  lo : Contact.height l = F
  hi : Contact.height r = F

end Peak77.Nominal
