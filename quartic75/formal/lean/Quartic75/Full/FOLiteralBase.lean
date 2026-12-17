import Quartic75.Full.FOPackedModel

/-! # Higher-precision intermediate enclosures for the quartic constants -/
namespace Full75.Literal
def S : ℤ := 2^2560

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

theorem Within.mul {a b} {x y} (hx : Within a x) (hy : Within b y) :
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

theorem Within.inv {a} {x} (h : Within a x) (hp : 0 < a.lo) :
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


set_option autoImplicit false
variable {a b : Box} {x y : ℝ}

theorem Within.num (n : ℕ) : Within ⟨S*n,S*n⟩ (n:ℝ) := by
  simp only [Within,Int.cast_mul,Int.cast_natCast,le_refl,and_self]

theorem Within.neg (h : Within a x) : Within a.neg (-x) := by
  simpa only [Within,Box.neg,Int.cast_neg,mul_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem Within.add (h : Within a x) (w : Within b y) : Within (a.add b) (x+y) := by
  simpa only [Within,Box.add,Int.cast_add,mul_add] using And.intro (add_le_add h.1 w.1) (add_le_add h.2 w.2)

theorem Within.sub (h : Within a x) (w : Within b y) : Within (a.add b.neg) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add w.neg

theorem Within.sq (h : Within a x) : Within (a.mul a) (x^2) := by
  simpa only [pow_two] using h.mul h

theorem Within.div (h : Within a x) (w : Within b y) (hn : 0 < b.lo) : Within (a.mul b.inv) (x/y) := by
  simpa only [div_eq_mul_inv] using h.mul (w.inv hn)

theorem Within.ndiv (h : Within a x) (w : Within b y) (hn : 0 < b.neg.lo) :
    Within (a.neg.mul b.neg.inv) (x/y) := by
  simpa only [neg_div_neg_eq] using h.neg.div w.neg hn

theorem Within.pos (h : Within a x) (ho : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_right ((Int.cast_pos.mpr ho).trans_le h.1) S_pos.le

theorem Within.negative (h : Within a x) (ho : a.hi < 0) : x < 0 :=
  neg_of_mul_neg_right (lt_of_le_of_lt h.2 (by exact_mod_cast ho)) S_pos.le

theorem Within.widen (h : Within a x) (ho : b.lo ≤ a.lo ∧ a.hi ≤ b.hi) : Within b x :=
  ⟨(Int.cast_le.mpr ho.1).trans h.1,h.2.trans (Int.cast_le.mpr ho.2)⟩

theorem Within.point (n : ℤ) : Within ⟨n,n⟩ ((n:ℝ)/S) := by
  simp only [Within,mul_div_cancel₀ _ S_pos.ne',le_refl,and_self]

theorem Within.round (h : Within a x) {v : ℤ}
    (ho : (v-1)*S ≤ Packed.S*a.lo ∧ Packed.S*a.hi ≤ (v+1)*S) :
    |(Packed.S:ℝ)*x-v| ≤ (1:ℤ) := by
  have hp : 0 ≤ (Packed.S:ℝ) := by unfold Packed.S Pack.unit; positivity
  have hl : ((v:ℝ)-1)*S ≤ (Packed.S:ℝ)*a.lo := by exact_mod_cast ho.1
  have hu : (Packed.S:ℝ)*a.hi ≤ ((v:ℝ)+1)*S := by exact_mod_cast ho.2
  have hh := mul_le_mul_of_nonneg_left h.1 hp
  have hk := mul_le_mul_of_nonneg_left h.2 hp
  rw [Int.cast_one,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ S_pos <;> linarith only [hl,hu,hh,hk]

end Full75.Literal
