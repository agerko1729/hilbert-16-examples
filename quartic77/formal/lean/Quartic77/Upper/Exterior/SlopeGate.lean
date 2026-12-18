import Quartic77.Upper.Exterior.SlopeResult

/-!
# Testing a lower bound on either signed derivative

All contact coordinates in this test are dyadic. Subdivision is
used only to enclose the two short univariate output polynomials.
-/
namespace Lower77.Box
open Quartic77.Packed Low77.Bounds Set
open MidChord.Poly (P ev)
open _root_.Dyadic (Box)
set_option autoImplicit false
variable {F x u : ℝ} {r : Result}

structure Gate where
  l : ℤ
  r : ℤ
  positive : Bool
  lower : ℤ

namespace Gate
variable {g : Gate} {a b : ℤ} {i : Bool}
def orient (h : Bool) (x : ℝ) := if h then x else -x
noncomputable def place := real 50
noncomputable def zone (g : Gate) := Icc (place g.l) (place g.r)
noncomputable def bound (g : Gate) := place g.lower

theorem place_le (h : a ≤ b) : place a ≤ place b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)
theorem place_lt (h : a < b) : place a < place b :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by positivity)

def horner (u : Box) : P → Box
  | [] => numI 0
  | v::p => (numI v).add (u.mul (horner u p))

theorem horner_fit {t : Box} (ht : Fit t u) (p : P) : Fit (horner t p) (ev p u) := by
  induction p with
  | nil => simpa only [horner,ev,Int.cast_zero] using numF 0
  | cons c p ih => exact (numF _).add (ht.mul ih)

def pull (r : Result) (a b : ℤ) :=
  intI (2*a-r.l-r.r) (2*b-r.l-r.r) (r.r-r.l)

theorem pull_fit (hr : r.l < r.r) (h : r.X u ∈ Icc (place a) (place b)) :
    Fit (pull r a b) u := by
  have hd : (0:ℝ) < ↑(r.r-r.l:ℤ) := Int.cast_pos.mpr (sub_pos.mpr hr)
  apply intF _ _ _ (sub_pos.mpr hr)
  rw [div_le_iff₀ hd,le_div_iff₀ hd]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  unfold place Result.X Result.low Result.high real at h
  constructor <;> linarith only [h.1,h.2]

def box (r : Result) (i sign : Bool) (a b : ℤ) :=
  let y := horner (pull r a b) (r.sig i)
  if sign then y else y.neg

private theorem box_fit (hr : r.l < r.r) (h : r.X u ∈ Icc (place a) (place b))
    (i sign : Bool) : Fit (box r i sign a b) (2^r.n*orient sign (r.val i u)) := by
  have he := horner_fit (pull_fit hr h) (r.sig i)
  have hp : 2^r.n*r.val i u = ev (r.sig i) u := mul_div_cancel₀ _ (by positivity)
  cases sign
  · simp only [orient,Bool.false_eq_true,if_false,mul_neg,hp]
    exact he.neg
  · simp only [orient,if_true,hp]
    exact he

def pass (g : Gate) (r : Result) (i : Bool) (a b : ℤ) :=
  (g.lower*2^r.exp+2^50)*2^r.n*_root_.Dyadic.S ≤ (box r i g.positive a b).lo*2^r.exp*2^50
  deriving Decidable

private theorem pass_lower (h : g.pass r i a b) (hr : r.l < r.r)
    (hx : r.X u ∈ Icc (place a) (place b)) : g.bound+dy r.exp ≤ orient g.positive (r.val i u) := by
  have ha := (box_fit hr hx i g.positive).1
  have hh : ((g.lower:ℝ)*2^r.exp+2^50)*2^r.n*_root_.Dyadic.S ≤
      ((box r i g.positive a b).lo:ℝ)*2^r.exp*2^50 := by exact_mod_cast h
  have hb := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity))
  let T := (2:ℝ)^r.n*_root_.Dyadic.S*(2^r.exp*2^50)
  have hp : 0 < T := mul_pos (mul_pos (by positivity) _root_.Dyadic.S_pos) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((g.lower:ℝ)*2^r.exp+2^50)*2^r.n*_root_.Dyadic.S := by
      unfold bound place real dy T
      field_simp
    _ ≤ _ := hb.trans_eq (by unfold T; ring)

def split (g : Gate) (r : Result) (i : Bool) : ℕ → ℤ → ℤ → Bool
  | 0,a,b => decide (g.pass r i a b)
  | k+1,a,b =>
    if g.pass r i a b then true
    else let m := (a+b)/2
         split g r i k a m && split g r i k m b

private theorem split_lower {k : ℕ} (h : g.split r i k a b = true) (hr : r.l < r.r)
    (hx : r.X u ∈ Icc (place a) (place b)) : g.bound+dy r.exp ≤ orient g.positive (r.val i u) := by
  induction k generalizing a b with
  | zero => exact pass_lower (of_decide_eq_true h) hr hx
  | succ k ih =>
    unfold split at h
    by_cases ha : g.pass r i a b
    · exact pass_lower ha hr hx
    rw [if_neg ha] at h
    obtain ⟨hl,hd⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total (r.X u) (place ((a+b)/2)) with hi|hi
    · exact ih hl ⟨hx.1,hi⟩
    · exact ih hd ⟨hi,hx.2⟩

def accept (g : Gate) (r : Result) (i : Bool) :=
  let a := max g.l r.l
  let b := min g.r r.r
  b < a ∨ g.split r i 16 a b = true
  deriving Decidable

theorem accept.bound (h : g.accept r i) (hr : r.Sound) (ht : Good F) (hs : Safe F)
    (hf : Lower77.l F ∈ g.zone) (hm : Lower77.l F ∈ Icc r.low r.high) :
    g.bound ≤ orient g.positive (Stack.target i F) := by
  obtain ⟨u,_,hu,hp⟩ := hr.covers ht hs hm
  have hl : r.X u ∈ Icc (place (max g.l r.l)) (place (min g.r r.r)) := by
    rw [hu]
    constructor
    · rcases le_total g.l r.l with he|he
      · rw [max_eq_right he]; exact hm.1
      · rw [max_eq_left he]; exact hf.1
    · rcases le_total g.r r.r with he|he
      · rw [min_eq_left he]; exact hf.2
      · rw [min_eq_right he]; exact hm.2
  rcases h with h|h
  · exact ((place_lt h).not_ge (hl.1.trans hl.2)).elim
  have he := split_lower h hr.1 hl
  have hv := abs_le.mp (hp i)
  unfold orient at he ⊢
  cases hpos : g.positive <;> simp [hpos] at he ⊢ <;> linarith only [he,hv.1,hv.2]

end Gate
end Lower77.Box
