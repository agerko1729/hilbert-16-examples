import Quartic75.Medium.MCData

/-!
# Integer polynomials on the interval [-1,1]

The head of a list is the constant coefficient. All computations
on lists below are on integers, including the signed rounding.
-/
namespace MidChord.Poly
open Set
set_option autoImplicit false

abbrev P := List ℤ
def plus : P → P → P
  | [], p => p
  | p, [] => p
  | c::p, d::q => (c+d) :: plus p q

def scale (c : ℤ) : P → P
  | [] => []
  | d::p => (c*d) :: scale c p

def times : P → P → P
  | [], _ => []
  | c::p, q => plus (scale c q) (0 :: times p q)

def down (d : ℤ) : P → P
  | [] => []
  | c::p => (c/d) :: down d p

def wt : P → ℤ
  | [] => 0
  | c::p => c.natAbs + wt p

def atZ : P → ℤ → ℤ
  | [], _ => 0
  | c::p, t => c + t * atZ p t

def idx (n : ℤ) : P → P
  | [] => []
  | c::p => (n*c) :: idx (n+1) p

def diff (p : P) := idx 1 p.tail

noncomputable section
def ev : P → ℝ → ℝ
  | [], _ => 0
  | c::p, t => c + t * ev p t

theorem ev_plus (p q : P) (t : ℝ) : ev (plus p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons c p h =>
    cases q with
    | nil => simp [ev,plus]
    | cons d q => rw [plus,ev,h,ev,ev,Int.cast_add]; ring

theorem ev_scale (c : ℤ) (p : P) (t : ℝ) : ev (scale c p) t = c * ev p t := by
  induction p with
  | nil => simp [ev,scale]
  | cons d p h => rw [scale,ev,h,ev,Int.cast_mul]; ring

theorem ev_times (p q : P) (t : ℝ) : ev (times p q) t = ev p t * ev q t := by
  induction p with
  | nil => simp [ev,times]
  | cons d p h => rw [times,ev_plus,ev_scale,ev,h,ev,Int.cast_zero]; ring

theorem atZ_ev (p : P) (z : ℤ) : ev p z = atZ p z := by
  induction p with
  | nil => simp [ev,atZ]
  | cons d p h => simp only [ev,atZ,h,Int.cast_add,Int.cast_mul]

theorem bound (p : P) {t : ℝ} (ht : |t| ≤ 1) : |ev p t| ≤ wt p := by
  induction p with
  | nil => simp [ev,wt]
  | cons c p ih =>
    rw [ev,wt,Int.cast_add,Int.natCast_natAbs,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

theorem ev_pos (p : P) (hp : wt p.tail ≤ p.headD 0) {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ ev p t := by
  cases p with
  | nil => simp [ev]
  | cons c p =>
    change wt p ≤ c at hp
    have hb := bound p ht
    have he : |t*ev p t| ≤ (c:ℝ) := by
      rw [abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ht).trans hb).trans (Int.cast_le.mpr hp)
    rw [ev]
    linarith only [(abs_le.mp he).1]

theorem round_one (c d : ℤ) (hd : 0 < d) : |(c:ℝ)/d - (c/d:ℤ)| ≤ 1 := by
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  have he : (c:ℝ) = ↑(c/d)*(d:ℝ)+↑(c%d) := by
    exact_mod_cast (Int.ediv_mul_add_emod c d).symm
  have h0 : (0:ℝ) ≤ ↑(c%d) := Int.cast_nonneg (Int.emod_nonneg c hd.ne')
  have h1 : ((c%d:ℤ):ℝ) ≤ d := Int.cast_le.mpr (Int.emod_lt_of_pos c hd).le
  rw [he,add_div,mul_div_cancel_right₀ _ hp.ne',add_sub_cancel_left,abs_of_nonneg (div_nonneg h0 hp.le)]
  exact (div_le_one hp).mpr h1

theorem round_poly (d : ℤ) (hd : 0 < d) (p : P) {t : ℝ} (ht : |t| ≤ 1) :
    |ev p t / d - ev (down d p) t| ≤ p.length := by
  induction p with
  | nil => simp [down,ev]
  | cons c p ih =>
    rw [ev,down,ev,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show (↑c + t*ev p t)/(d:ℝ) - (↑(c/d) + t*ev (down d p) t) =
      t*(ev p t/d-ev (down d p) t) + ((c:ℝ)/d-↑(c/d)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (round_one c d hd))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

private theorem ev_idx (p : P) (t : ℝ) (n : ℤ) :
    ev (idx n p) t = n*ev p t + t*ev (diff p) t := by
  induction p generalizing n with
  | nil => simp [ev,idx,diff]
  | cons c p ih =>
    change ev (idx n (c::p)) t = n*ev (c::p) t + t*ev (idx 1 p) t
    rw [idx,ev,ih (n+1),ih 1,ev,Int.cast_mul,Int.cast_add,Int.cast_one]
    ring

theorem ev_der (p : P) (t : ℝ) : HasDerivAt (ev p) (ev (diff p) t) t := by
  induction p with
  | nil => exact hasDerivAt_const t (0:ℝ)
  | cons c p ih =>
    change HasDerivAt (fun x => (c:ℝ) + x*ev p x) (ev (idx 1 p) t) t
    rw [ev_idx,Int.cast_one]
    exact ((hasDerivAt_id' t).mul ih).const_add _

end
end MidChord.Poly
