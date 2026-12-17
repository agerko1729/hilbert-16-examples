import Quartic75.Low.LOData
import Quartic75.Medium.MCInput

/-! # Integer arithmetic for bounded real expressions on the wall -/
namespace LowChord.Bounds
open Quartic75 Dyadic
set_option autoImplicit false

def Fit (a : Box) (x : ℝ) := Within a x
def numI (n : ℤ) : Box := ⟨S*n,S*n⟩
def intI (l r n : ℤ) := Box.div ⟨S*l,S*r⟩ n
def input (m : MidChord.Poly.Model) : Box := ⟨m.p.headD 0 - m.err, m.p.headD 0 + m.err⟩
def subI (a b : Box) := a.add b.neg
def divI (a b : Box) := a.mul b.inv
def sqI (a : Box) := a.mul a
def powI (a : Box) : ℕ → Box
  | 0 => numI 1
  | i+1 => (powI a i).mul a

variable {a b : Box} {x y : ℝ}

theorem numF (n : ℤ) : Fit (numI n) n := by simp [Fit,Within,numI]
theorem oneF : Fit (numI 1) 1 := by simpa only [Int.cast_one] using numF 1
theorem twoF : Fit (numI 2) 2 := by simpa only [Int.cast_ofNat] using numF 2
theorem threeF : Fit (numI 3) 3 := by simpa only [Int.cast_ofNat] using numF 3
theorem fiveF : Fit (numI 5) 5 := by simpa only [Int.cast_ofNat] using numF 5

private theorem ev_zero (p : MidChord.Poly.P) : MidChord.Poly.ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [MidChord.Poly.ev]

theorem input_fit {m : MidChord.Poly.Model} (h : MidChord.Poly.Model.Fits 0 m x) : Fit (input m) x := by
  unfold MidChord.Poly.Model.Fits at h
  rw [ev_zero,abs_le] at h
  change _ ≤ (S:ℝ)*x-(m.p.headD 0:ℤ) ∧ (S:ℝ)*x-(m.p.headD 0:ℤ) ≤ _ at h
  simp only [Fit,Within,input,Int.cast_sub,Int.cast_add]
  constructor <;> linarith only [h.1,h.2]

def pI := input MidChord.Input.p
theorem pF : Fit pI (Data.p:ℝ) := input_fit MidChord.Input.p_fits
def qI := input MidChord.Input.q
theorem qF : Fit qI (Data.q:ℝ) := input_fit MidChord.Input.q_fits
def dI := input MidChord.Input.d
theorem dF : Fit dI (Data.d:ℝ) := input_fit MidChord.Input.d_fits
def mI := input MidChord.Input.m
theorem mF : Fit mI Chart.m := input_fit MidChord.Input.m_fits
def a0I := input MidChord.Input.a0
theorem a0F : Fit a0I (Data.a0:ℝ) := input_fit MidChord.Input.a0_fits
def a1I := input MidChord.Input.a1
theorem a1F : Fit a1I (Data.a1:ℝ) := input_fit MidChord.Input.a1_fits
def a2I := input MidChord.Input.a2
theorem a2F : Fit a2I (Data.a2:ℝ) := input_fit MidChord.Input.a2_fits
def a3I := input MidChord.Input.a3
theorem a3F : Fit a3I (Data.a3:ℝ) := input_fit MidChord.Input.a3_fits
def a4I := input MidChord.Input.a4
theorem a4F : Fit a4I (Data.a4:ℝ) := input_fit MidChord.Input.a4_fits
def a5I := input MidChord.Input.a5
theorem a5F : Fit a5I (Data.a5:ℝ) := input_fit MidChord.Input.a5_fits
def gI := input MidChord.Input.g
theorem gF : Fit gI (Data.g:ℝ) := input_fit MidChord.Input.g_fits
def t0I := input MidChord.Input.t0
theorem t0F : Fit t0I (Data.t0:ℝ) := input_fit MidChord.Input.t0_fits
def t1I := input MidChord.Input.t1
theorem t1F : Fit t1I (Data.t1:ℝ) := input_fit MidChord.Input.t1_fits
def t3I := input MidChord.Input.t3
theorem t3F : Fit t3I (Data.t3:ℝ) := input_fit MidChord.Input.t3_fits
def t5I := input MidChord.Input.t5
theorem t5F : Fit t5I (Data.t5:ℝ) := input_fit MidChord.Input.t5_fits
def cI := input MidChord.Input.c
theorem cF : Fit cI (Data.c:ℝ) := input_fit MidChord.Input.c_fits
def eI := input MidChord.Input.e
theorem eF : Fit eI (Data.e:ℝ) := input_fit MidChord.Input.e_fits

theorem intF (l r n : ℤ) (hn : 0 < n) (h : (l:ℝ)/n ≤ x ∧ x ≤ (r:ℝ)/n) :
    Fit (intI l r n) x := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr hn
  have hh : Within ⟨S*l,S*r⟩ (x*(n:ℝ)) := by
    simp only [Within,Int.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h.1) S_pos.le,
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp h.2) S_pos.le⟩
  have hv := div_within hh hn
  rwa [mul_div_cancel_right₀ _ hp.ne'] at hv

namespace Fit
theorem add (h : Fit a x) (k : Fit b y) : Fit (a.add b) (x+y) := by
  simp only [Fit,Within,Box.add,Int.cast_add,_root_.mul_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem neg (h : Fit a x) : Fit a.neg (-x) := by
  simp only [Fit,Within,Box.neg,Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem sub (h : Fit a x) (k : Fit b y) : Fit (subI a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
theorem mul (h : Fit a x) (k : Fit b y) : Fit (a.mul b) (x*y) := mul_within h k
theorem sq (h : Fit a x) : Fit (sqI a) (x^2) := by rw [pow_two]; exact h.mul h
theorem pow (h : Fit a x) (n : ℕ) : Fit (powI a n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact oneF
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem div (h : Fit a x) (k : Fit b y) (hp : 0 < b.lo) : Fit (divI a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (inv_within k hp)
theorem sqrt (h : Fit a x) (b : Box) (hb : sqrtOK a b) : Fit b (Real.sqrt x) := sqrt_within h hb

theorem range (h : Fit a x) (l r n : ℤ)
    (hh : 0 < n ∧ l*S ≤ a.lo*n ∧ a.hi*n ≤ r*S) : (l:ℝ)/n ≤ x ∧ x ≤ (r:ℝ)/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr hh.1
  have hl : (l:ℝ)*S ≤ (a.lo:ℝ)*n := by exact_mod_cast hh.2.1
  have hr : (a.hi:ℝ)*n ≤ (r:ℝ)*S := by exact_mod_cast hh.2.2
  constructor
  · apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ S_pos
    linarith only [mul_le_mul_of_nonneg_right h.1 hp.le,hl]
  · apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ S_pos
    linarith only [mul_le_mul_of_nonneg_right h.2 hp.le,hr]

theorem mono (h : Fit a x) (b : Box) (hh : b.lo ≤ a.lo ∧ a.hi ≤ b.hi) : Fit b x :=
  ⟨(Int.cast_le.mpr hh.1).trans h.1,h.2.trans (Int.cast_le.mpr hh.2)⟩
end Fit
end LowChord.Bounds
