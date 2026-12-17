import Quartic75.Exterior.PKTurn
import Quartic75.Exterior.PKInitial
import Quartic75.Exterior.PKAnchorBase
import Quartic75.Low.LOEndBase

/-! # Integer enclosures of the two turning and two contact equations -/
namespace PKChord.Cert
open Quartic75
open Dyadic (S S_pos Box)
open LowChord.Bounds
open MidChord.Poly.Model (val)
set_option autoImplicit false

def lit (v : ℤ) : Box := ⟨v,v⟩
def ti (v : ℤ) := subI (qI.mul (subI (numI 1) (lit v))) (numI 1)
def ki (v : Box) := subI (subI (numI 1) (pI.mul (sqI (XI true v)))) (qI.mul (sqI (XI false v)))
def di (v : Box) := ((QI v).mul (KdI v)).add ((mI.mul (ki v)).mul (QdI v))
def zi (b a s : Box) := subI b ((subI b a).mul ((sqI s).mul (subI (numI 3) ((numI 2).mul s))))

def slot (a : Box) (l r n : ℤ) : Prop := 0 < n ∧ l*S < a.lo*n ∧ a.hi*n < r*S
  deriving Decidable

def relative (a b : Box) (n : ℤ) : Prop := 0 < n ∧ -b.lo ≤ a.lo*n ∧ a.hi*n ≤ b.lo
  deriving Decidable

noncomputable section
variable {x y : ℝ} {a b : Box} {l r n : ℤ}

theorem litF (v : ℤ) : Fit (lit v) (val v) := by
  change (v:ℝ) ≤ (S:ℝ)*((v:ℝ)/S) ∧ (S:ℝ)*((v:ℝ)/S) ≤ v
  rw [mul_div_cancel₀ _ S_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

theorem tiF (v : ℤ) : Fit (ti v) (tauR v) := (qF.mul (oneF.sub (litF v))).sub oneF
theorem kiF (v : ℤ) : Fit (ki (lit v)) (K (val v)) :=
  (oneF.sub (pF.mul (XF true (litF v)).sq)).sub (qF.mul (XF false (litF v)).sq)
theorem diF (v : ℤ) : Fit (di (lit v)) (den (val v)) :=
  ((QF (litF v)).mul (KdF (litF v))).add ((mF.mul (kiF v)).mul (QdF (litF v)))
theorem ziF (u v s : ℤ) : Fit (zi (lit u) (lit v) (lit s)) (zz (val u) (val v) (val s)) :=
  (litF u).sub (((litF u).sub (litF v)).mul ((litF s).sq.mul (threeF.sub (twoF.mul (litF s)))))

theorem slot.bounds (h : slot a l r n) (hf : Fit a x) :
    (l:ℝ)/n < x ∧ x < (r:ℝ)/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr h.1
  have hl : (l:ℝ)*S < (a.lo:ℝ)*n := by exact_mod_cast h.2.1
  have hr : (a.hi:ℝ)*n < (r:ℝ)*S := by exact_mod_cast h.2.2
  constructor
  · apply (div_lt_iff₀ hp).mpr
    apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [mul_le_mul_of_nonneg_right hf.1 hp.le,hl]
  · apply (lt_div_iff₀ hp).mpr
    apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [mul_le_mul_of_nonneg_right hf.2 hp.le,hr]

theorem relative.bound (h : relative a b n) (hf : Fit a x) (hg : Fit b y) : |x| ≤ y/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr h.1
  have hl : -(b.lo:ℝ) ≤ (a.lo:ℝ)*n := by exact_mod_cast h.2.1
  have hr : (a.hi:ℝ)*n ≤ (b.lo:ℝ) := by exact_mod_cast h.2.2
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ S_pos <;>
    linarith only [mul_le_mul_of_nonneg_right hf.1 hp.le,
      mul_le_mul_of_nonneg_right hf.2 hp.le,hl,hr,hg.1]

end
end PKChord.Cert

