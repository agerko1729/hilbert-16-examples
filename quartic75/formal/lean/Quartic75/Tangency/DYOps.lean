import Quartic75.ChordSigns

/-!
# Enclosures of exact real expressions

The unit of the integer endpoints is the reciprocal of S. The proof
of an enclosure applies pointwise on the entire interval xiBox.
-/
namespace Dyadic

def S : ℤ := 2^1200

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

def Within (i : Box) (x : ℝ) : Prop :=
  (i.lo:ℝ) ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ (i.hi:ℝ)

def xiBox : Box :=
  ⟨78015885682518062522309494297038090879317157043491339491831181281118121974689875903897192043206192258439481511244784357314175268540016627285146966772047819544953789161122447573091485738441999651421625602255270190678718486015496229355863365252223706047199786906424745806920501686574435856906527005232562229505622194947172494266306078005041368506285802849766363,
   78015885682518062522309494297038090879317157043491339491831181281118121974689875903897192043206192258439481511244784357314175268540016627285146966772047819544953789161122447573091485738441999651421625602255270190678718486015496229355863365252223706047199786906424745806920501686574435856906527005232562229505622194947172494266306078005041368506285802883320795⟩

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

noncomputable section

structure V (b : Box) where
  val : ℝ → ℝ
  ok : ∀ t, Within xiBox t → Within b (val t)

def root : V xiBox := ⟨id, fun _ h => h⟩

def fixed {b : Box} (x : ℝ) (h : Within b x) : V b :=
  ⟨fun _ => x, fun _ _ => h⟩

def num (n : ℤ) : V ⟨S*n,S*n⟩ :=
  fixed n (by simp only [Within,Int.cast_mul,le_refl,and_self])

variable {a b : Box}

def negate (x : V a) : V a.neg :=
  ⟨fun t => -x.val t, by
    intro t h
    obtain ⟨l,u⟩ := x.ok t h
    simpa only [Within,Box.neg,Int.cast_neg,_root_.mul_neg] using And.intro (neg_le_neg u) (neg_le_neg l)⟩

def plus (x : V a) (y : V b) : V (a.add b) :=
  ⟨fun t => x.val t + y.val t, by
    intro t h
    obtain ⟨l,u⟩ := x.ok t h
    obtain ⟨l',u'⟩ := y.ok t h
    simpa only [Within,Box.add,Int.cast_add,_root_.mul_add] using And.intro (add_le_add l l') (add_le_add u u')⟩

def prod (x : V a) (y : V b) : V (a.mul b) :=
  ⟨fun t => x.val t * y.val t, fun t h => mul_within (x.ok t h) (y.ok t h)⟩

def scale (n : ℕ) (x : V a) : V (Box.scale n a) :=
  ⟨fun t => n * x.val t, by
    intro t h
    obtain ⟨l,u⟩ := x.ok t h
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [Within,Box.scale,Int.cast_mul,Int.cast_natCast,mul_left_comm (S:ℝ) (n:ℝ)]
    exact ⟨mul_le_mul_of_nonneg_left l h0, mul_le_mul_of_nonneg_left u h0⟩⟩

def divide (n : ℕ) (x : V a) : V (a.div (n+1)) :=
  ⟨fun t => x.val t / (↑((n:ℤ)+1):ℝ),
    fun t h => div_within (x.ok t h) (by omega)⟩

def invert (x : V a) (hp : 0 < a.lo) : V a.inv :=
  ⟨fun t => (x.val t)⁻¹, fun t h => inv_within (x.ok t h) hp⟩

def radical (x : V a) (b : Box) (hs : sqrtOK a b) : V b :=
  ⟨fun t => Real.sqrt (x.val t), fun t h => sqrt_within (x.ok t h) hs⟩

def same (x : V a) (b : Box) (h : a = b) : V b :=
  ⟨x.val, fun t ht => h ▸ x.ok t ht⟩

def Box.factor (n k : ℕ) (a : Box) : Box :=
  (Box.mk (n*S*a.lo^k) (n*S*a.hi^k)).div (S^k)

def factor (n k : ℕ) (x : V a) (hp : 0 ≤ a.lo) : V (Box.factor n k a) :=
  ⟨fun t => (n:ℝ)*x.val t ^ k, by
    intro t ht
    obtain ⟨l,u⟩ := x.ok t ht
    have ha : (0:ℝ) ≤ a.lo := by exact_mod_cast hp
    have hn : 0 ≤ (n:ℝ)*(S:ℝ) := mul_nonneg (Nat.cast_nonneg _) S_pos.le
    have g : Within (Box.mk (n*S*a.lo^k) (n*S*a.hi^k))
        ((n:ℝ)*x.val t^k*(S:ℝ)^k) := by
      simp only [Within,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      rw [show (S:ℝ)*((n:ℝ)*x.val t^k*(S:ℝ)^k) =
          ((n:ℝ)*(S:ℝ))*((S:ℝ)*x.val t)^k by rw [mul_pow]; ring]
      exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha l k) hn,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans l) u k) hn⟩
    have g' := div_within g (pow_pos Si_pos k)
    simpa only [Int.cast_pow,mul_div_cancel_right₀ _ (pow_pos S_pos k).ne'] using g'⟩

def absolute (x : V a) : V ⟨0,max (-a.lo) a.hi⟩ :=
  ⟨fun t => |x.val t|, by
    intro t ht
    obtain ⟨l,u⟩ := x.ok t ht
    unfold Within
    simp only [Int.cast_zero,Int.cast_max,Int.cast_neg]
    constructor
    · exact mul_nonneg S_pos.le (abs_nonneg _)
    · rw [← abs_of_pos S_pos, ← abs_mul, abs_le]
      exact ⟨(by linarith [le_max_left (-(a.lo:ℝ)) (a.hi:ℝ)]), u.trans (le_max_right _ _)⟩⟩

theorem tail_sound (x : V a) (hn : 10^17*a.hi < S) (t : ℝ) (ht : Within xiBox t) :
    x.val t < 1/10^17 := by
  have h := (x.ok t ht).2
  have u : 10^17*(a.hi:ℝ) < (S:ℝ) := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ S_pos.le
  linarith

def floorOK (b : Box) (n : ℤ) : Prop :=
  n*S < 10^10*b.lo ∧ 10^10*b.hi < (n+1)*S
deriving Decidable

theorem floor_sound (x : V a) (n : ℤ) (hn : floorOK a n) (t : ℝ)
    (ht : Within xiBox t) :
    (n:ℝ) < 10^10*x.val t ∧ 10^10*x.val t < (n:ℝ)+1 := by
  have h := x.ok t ht
  have l : (n:ℝ)*(S:ℝ) < 10^10*(a.lo:ℝ) := by exact_mod_cast hn.1
  have u : 10^10*(a.hi:ℝ) < ((n:ℝ)+1)*S := by exact_mod_cast hn.2
  constructor
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    calc
      _ < 10^10*(a.lo:ℝ) := l
      _ ≤ 10^10*((S:ℝ)*x.val t) := mul_le_mul_of_nonneg_left h.1 (by positivity)
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    calc
      _ = 10^10*((S:ℝ)*x.val t) := by ring
      _ ≤ 10^10*(a.hi:ℝ) := mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ < _ := u

end
end Dyadic
