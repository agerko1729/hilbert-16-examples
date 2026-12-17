import Quartic75.Low.RCPoint
import Quartic75.Low.RCBox

/-! # Integer checks of the coefficients of the scalar differential equation -/
namespace EllipseRef
set_option autoImplicit false

def midB (i j : ℤ) := (Box.num (i+j)).div 64
def stepB (i j : ℤ) := (Box.num (j-i)).div 64
def QB (C R : Box) (i j : ℤ) := C + (R-C)*(midB i j*midB i j)
def uB (C R : Box) (i j : ℤ) :=
  Box.num 2*(R-C)*midB i j*stepB i j/QB C R i j
def vB (C R : Box) (i j : ℤ) :=
  (R-C)*(stepB i j*stepB i j)/QB C R i j

def matchB (a : Box) (n k : ℤ) : Prop :=
  n-guardDigits ≤ a.lo ∧ a.hi ≤ n+guardDigits ∧ -S*k ≤ a.lo ∧ a.hi ≤ S*k
deriving Decidable

def unitB (a : Box) := S ≤ a.lo*100 ∧ a.hi ≤ S
deriving Decidable

def fitsB (a c r : Box) (i j : ℤ) (p : Params) : Prop :=
  ((r-c)*stepB i j).hi ≤ 0 ∧ 0 < a.lo ∧ unitB c ∧ unitB r ∧
  (0 ≤ i ∧ i ≤ 32) ∧ (0 ≤ j ∧ j ≤ 32) ∧ 0 < (QB c r i j).lo ∧
  matchB (uB c r i j) p.u 2 ∧ matchB (vB c r i j) p.v 2 ∧
  matchB (a*uB c r i j) p.x 4000 ∧
  matchB ((Box.num 2*a+Box.num 1)*vB c r i j) p.y 4000
deriving Decidable

noncomputable section
variable {i j k n : ℤ} {a c r : Box} {α C R : ℝ} {p : Params}

private theorem unit_real (h : Within a α) (hu : unitB a) : 1/100 ≤ α ∧ α ≤ 1 := by
  have hl : (S:ℝ) ≤ a.lo*100 := by exact_mod_cast hu.1
  have hv : (a.hi:ℝ) ≤ S := by exact_mod_cast hu.2
  constructor
  · apply (mul_le_mul_iff_of_pos_left Sp).mp
    linarith only [hl,h.1]
  · apply (mul_le_mul_iff_of_pos_left Sp).mp
    linarith only [hv,h.2]

private theorem match_real (h : Within a α) (hm : matchB a n k) :
    |val n-α| ≤ guard ∧ |α| ≤ (k:ℝ) := by
  obtain ⟨hl,hu,hL,hU⟩ := hm
  have l : (n:ℝ)-guardDigits ≤ a.lo := by exact_mod_cast hl
  have v : (a.hi:ℝ) ≤ n+guardDigits := by exact_mod_cast hu
  have l' : -(S:ℝ)*k ≤ a.lo := by exact_mod_cast hL
  have v' : (a.hi:ℝ) ≤ S*k := by exact_mod_cast hU
  constructor
  · unfold guard val
    rw [show (n:ℝ)/S-α = ((n:ℝ)-(S:ℝ)*α)/(S:ℝ) by field_simp [Sp.ne'],
      abs_div, abs_of_pos Sp,div_le_div_iff_of_pos_right Sp,abs_le]
    constructor <;> linarith only [l,v,h.1,h.2]
  · rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_of_pos_left Sp).mp <;>
      linarith only [l',v',h.1,h.2]

theorem fits_real (ha : Within a α) (hc : Within c C) (hr : Within r R)
    (hf : fitsB a c r i j p) :
    Good α C R i j ∧
    Fits p (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j) ∧
    Range (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j) := by
  obtain ⟨hn,hp,hc',hr',hi,hj,hq,h1,h2,h3,h4⟩ := hf
  have hmid : Within (midB i j) (mid i j) := by
    simpa only [midB,mid,Int.cast_add,Int.cast_ofNat] using
      div_within (Within.num (i+j)) (show (0:ℤ)<64 by decide)
  have hstep : Within (stepB i j) (step i j) := by
    simpa only [stepB,step,Int.cast_sub,Int.cast_ofNat] using
      div_within (Within.num (j-i)) (show (0:ℤ)<64 by decide)
  have hD := hr.sub hc
  have hanti := hD.mul hstep
  have hN : (R-C)*step i j ≤ 0 := nonpos_of_mul_nonpos_right
    (hanti.2.trans (Int.cast_nonpos.mpr hn)) Sp
  have hA : 0 < α := pos_of_mul_pos_right ((Int.cast_pos.mpr hp).trans_le ha.1) Sp.le
  refine ⟨⟨hN,hA,unit_real hc hc',unit_real hr hr',hi,hj⟩,?_⟩
  have hQ : Within (QB c r i j) (Q C R (mid i j)) := hc.add (hD.mul hmid.sq)
  have two : Within (Box.num 2) 2 := by simpa only [Int.cast_ofNat] using Within.num 2
  have hU : Within (uB c r i j) (u C R i j) :=
    (((two.mul hD).mul hmid).mul hstep).div hQ hq
  have hV : Within (vB c r i j) (v C R i j) := (hD.mul hstep.sq).div hQ hq
  have f1 := match_real hU h1
  have f2 := match_real hV h2
  have f3 := match_real (ha.mul hU) h3
  have f4 := match_real (((two.mul ha).add Within.one).mul hV) h4
  simp only [Int.cast_ofNat] at f1 f2 f3 f4
  exact ⟨⟨f1.1,f2.1,f3.1,f4.1⟩,⟨f1.2,f2.2,f3.2,f4.2⟩⟩

#print axioms fits_real
end
end EllipseRef
