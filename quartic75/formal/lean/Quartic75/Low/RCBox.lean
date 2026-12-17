import Quartic75.Low.RCData
import Quartic75.ChordSigns

/-! # Scalar intervals for the normalized ellipse moments

Adapted from Quartic75.Tangency.DYOps for the precision of RCData.
-/
namespace EllipseRef
structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

def Within (i : Box) (x : ℝ) : Prop :=
  (i.lo:ℝ) ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ (i.hi:ℝ)

theorem Si_pos : 0 < S := by unfold S; positivity
theorem S_pos : 0 < (S:ℝ) := by exact_mod_cast Si_pos

def span (lo w : ℤ) : Box := ⟨lo,lo+w⟩

def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.scale (n : ℕ) (a : Box) : Box := ⟨n*a.lo,n*a.hi⟩
def Box.div (a : Box) (d : ℤ) : Box := ⟨a.lo/d,-((-a.hi)/d)⟩
def Box.inv (a : Box) : Box := ⟨(S*S)/a.hi,-((- (S*S))/a.lo)⟩
def Box.mulInt (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
def Box.mul (a b : Box) : Box := (a.mulInt b).div S

private theorem down (a d : ℤ) (hd : 0 < d) :
    (↑(a/d) : ℝ) ≤ (a:ℝ) / d := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hd)]
  exact_mod_cast Int.ediv_mul_le a hd.ne'

private theorem up (a d : ℤ) (hd : 0 < d) :
    (a:ℝ) / d ≤ (↑(-((-a)/d)) : ℝ) := by
  have h := neg_le_neg (down (-a) d hd)
  simpa only [Int.cast_neg,neg_div,neg_neg] using h

theorem div_within {a} {x} (h : Within a x) {d : ℤ} (hd : 0 < d) :
    Within (a.div d) (x/(d:ℝ)) := by
  unfold Within Box.div
  rw [← mul_div_assoc]
  have hd' : (0:ℝ) ≤ d := (Int.cast_pos.mpr hd).le
  exact ⟨(down _ _ hd).trans (div_le_div_of_nonneg_right h.1 hd'),
    (div_le_div_of_nonneg_right h.2 hd').trans (up _ _ hd)⟩

private theorem line {a b x k l u : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : l ≤ k*a ∧ k*a ≤ u) (hb : l ≤ k*b ∧ k*b ≤ u) :
    l ≤ k*x ∧ k*x ≤ u := by
  rcases le_total 0 k with hk|hk
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hx.2 hk),
      (mul_le_mul_of_nonpos_left hx.1 hk).trans ha.2⟩

theorem mul_within {a b} {x y} (hx : Within a x) (hy : Within b y) :
    Within (a.mul b) (x*y) := by
  let j := a.mulInt b
  have corner {p : ℤ} (hp : p = a.lo*b.lo ∨ p = a.lo*b.hi ∨
      p = a.hi*b.lo ∨ p = a.hi*b.hi) : (j.lo:ℝ) ≤ p ∧ (p:ℝ) ≤ j.hi := by
    have h : j.lo ≤ p ∧ p ≤ j.hi := by
      dsimp [j,Box.mulInt]
      rcases hp with rfl|rfl|rfl|rfl <;> omega
    exact_mod_cast h
  have row (k : ℤ) (hk : k = a.lo ∨ k = a.hi) :
      (j.lo:ℝ) ≤ (S:ℝ)*y*k ∧ (S:ℝ)*y*k ≤ j.hi := by
    have hp := corner (p := k*b.lo) (by rcases hk with rfl | rfl <;> simp)
    have hq := corner (p := k*b.hi) (by rcases hk with rfl | rfl <;> simp)
    rw [Int.cast_mul] at hp hq
    rw [_root_.mul_comm ((S:ℝ)*y)]
    exact line hy hp hq
  have h : Within j ((x*y)*(S:ℝ)) := by
    unfold Within
    rw [show (S:ℝ)*((x*y)*(S:ℝ)) = (S:ℝ)*y*((S:ℝ)*x) by ring]
    exact line hx (row _ (Or.inl rfl)) (row _ (Or.inr rfl))
  simpa only [mul_div_cancel_right₀ _ S_pos.ne'] using div_within h Si_pos

theorem inv_within {a} {x} (h : Within a x) (hp : 0 < a.lo) :
    Within a.inv x⁻¹ := by
  have hL : (0:ℝ) < a.lo := Int.cast_pos.mpr hp
  have hs := hL.trans_le h.1
  have hh : 0 < a.hi := Int.cast_pos.mp (hs.trans_le h.2)
  have mid : (↑(S*S):ℝ) / ((S:ℝ)*x) = (S:ℝ)*x⁻¹ := by
    rw [Int.cast_mul, mul_div_mul_left _ _ S_pos.ne', div_eq_mul_inv]
  have hS : (0:ℝ) ≤ (↑(S*S):ℝ) := by rw [Int.cast_mul]; exact mul_self_nonneg _
  unfold Within Box.inv
  rw [← mid]
  exact ⟨(down _ _ hh).trans (div_le_div_of_nonneg_left hS hs h.2),
    (div_le_div_of_nonneg_left hS hL h.1).trans (up _ _ hp)⟩

def sqrtOK (a b : Box) : Prop :=
  0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo*b.lo ≤ S*a.lo ∧ S*a.hi ≤ b.hi*b.hi
deriving Decidable

theorem sqrt_within {a b} {x} (h : Within a x) (hs : sqrtOK a b) :
    Within b (Real.sqrt x) := by
  obtain ⟨hl,hh,hl',hh'⟩ := hs
  have l0 : (0:ℝ) ≤ b.lo := by exact_mod_cast hl
  have h0 : (0:ℝ) ≤ b.hi := by exact_mod_cast hh
  have l2 : (b.lo:ℝ)*b.lo ≤ (S:ℝ)*a.lo := by exact_mod_cast hl'
  have h2 : (S:ℝ)*a.hi ≤ (b.hi:ℝ)*b.hi := by exact_mod_cast hh'
  have l := l2.trans (mul_le_mul_of_nonneg_left h.1 S_pos.le)
  have u := (mul_le_mul_of_nonneg_left h.2 S_pos.le).trans h2
  have x0 : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_right _ S_pos
    apply nonneg_of_mul_nonneg_right _ S_pos
    exact (mul_self_nonneg _).trans l
  have t0 : 0 ≤ (S:ℝ)*Real.sqrt x := mul_nonneg S_pos.le (Real.sqrt_nonneg _)
  have ht : ((S:ℝ)*Real.sqrt x)^2 = (S:ℝ)*((S:ℝ)*x) := by
    rw [mul_pow,Real.sq_sqrt x0]; ring
  exact ⟨(sq_le_sq₀ l0 t0).mp (by rw [ht,pow_two]; exact l),
    (sq_le_sq₀ t0 h0).mp (by rw [ht,pow_two]; exact u)⟩


def Box.num (n : ℤ) : Box := ⟨S*n,S*n⟩
def Box.around (n w : ℤ) : Box := ⟨n-w,n+w⟩

instance : Neg Box := ⟨Box.neg⟩
instance : Add Box := ⟨Box.add⟩
instance : Sub Box := ⟨fun a b => a + (-b)⟩
instance : Mul Box := ⟨Box.mul⟩
instance : Div Box := ⟨fun a b => a * b.inv⟩

namespace Within
set_option autoImplicit false
variable {a b : Box} {x y : ℝ}
theorem num (n : ℤ) : Within (Box.num n) (n:ℝ) :=
  by simp only [Box.num, Within,Int.cast_mul,le_refl,and_self]

theorem around (n w : ℤ) (h : |(S:ℝ)*x-(n:ℝ)| ≤ (w:ℝ)) :
    Within (Box.around n w) x := by
  simp only [Within,Box.around,Int.cast_add,Int.cast_sub]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl,hu]

theorem fit (n : ℤ) (h : |(S:ℝ)*x-(n:ℝ)| ≤ 1) :
    Within (Box.around n 1) x := around n 1 (by simpa only [Int.cast_one] using h)

theorem neg (h : Within a x) : Within (-a) (-x) := by
  change Within a.neg _
  simpa only [Within,Box.neg,Int.cast_neg,mul_neg] using
    And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem add (h : Within a x) (j : Within b y) : Within (a+b) (x+y) := by
  change Within (a.add b) _
  simpa only [Within,Box.add,Int.cast_add,mul_add] using
    And.intro (add_le_add h.1 j.1) (add_le_add h.2 j.2)

theorem sub (h : Within a x) (j : Within b y) : Within (a-b) (x-y) := by
  rw [sub_eq_add_neg x y]
  exact h.add j.neg

theorem mul (h : Within a x) (j : Within b y) : Within (a*b) (x*y) := mul_within h j
theorem div (h : Within a x) (j : Within b y) (hp : 0 < b.lo) : Within (a/b) (x/y) := by
  rw [div_eq_mul_inv x y]
  exact h.mul (inv_within j hp)

theorem sq (h : Within a x) : Within (a*a) (x^2) := by rw [pow_two]; exact h.mul h
theorem one : Within (Box.num 1) 1 := by simpa only [Int.cast_one] using num 1

theorem weaken (h : Within a x) (hb : b.lo ≤ a.lo ∧ a.hi ≤ b.hi) : Within b x :=
  ⟨(Int.cast_le.mpr hb.1).trans h.1, h.2.trans (Int.cast_le.mpr hb.2)⟩

end Within
end EllipseRef
