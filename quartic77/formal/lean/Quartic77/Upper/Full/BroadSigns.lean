import Quartic77.Upper.Full.GridTrace

/-! A projective substitution proves positivity of a univariate
integer polynomial on a rational interval. -/
namespace Whole77.Broad.Pos
open MidChord.Poly
set_option autoImplicit false
def warp (a d : ℤ) : P → P×P
  | [] => ([],[1])
  | c::p =>
    let (q,r) := warp a d p
    let h := times [d,1] r
    (plus (MidChord.Poly.scale c h) (times [a,1] q),h)
def coeffs : P → Bool
  | [] => true
  | c::p => decide (0≤c) && coeffs p
def cut (k : ℕ) : P → P :=
  match k with
  | 0 => fun p => [-wt p]
  | k+1 => fun p => p.headD 0 :: cut k p.tail

def cert (a d : ℤ) (k : ℕ) (p : P) : Prop :=
  0 < d ∧ 0 ≤ atZ (cut (2*k) p) 1 ∧ coeffs (warp a d (cut (2*k) p)).1
  deriving Decidable
noncomputable section

theorem pair (a : ℤ) (x : ℝ) : ev [a,1] x=a+x := by simp [ev]
theorem warped (a d : ℤ) (p : P) {x y : ℝ} (he : ((d:ℝ)+y)*x=(a:ℝ)+y) :
    ev (warp a d p).1 y=((d:ℝ)+y)^p.length*ev p x ∧ ev (warp a d p).2 y=((d:ℝ)+y)^p.length := by
  induction p with
  | nil => simp [warp,ev]
  | cons c p ih =>
    change ev (plus (MidChord.Poly.scale c (times [d,1] (warp a d p).2)) (times [a,1] (warp a d p).1)) y = _ ∧
      ev (times [d,1] (warp a d p).2) y=_
    simp only [ev_plus,ev_scale,ev_times,pair,ih.1,ih.2,List.length_cons,pow_succ]
    rw [←he,ev]
    constructor <;> ring

theorem by_coeff (p : P) (hp : coeffs p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    simp only [coeffs,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact add_nonneg (Int.cast_nonneg hp.1) (mul_nonneg hx (ih hp.2))

theorem cut_eq (k : ℕ) (p : P) (x : ℝ) :
    ev p x - ev (cut k p) x=x^k*(ev (p.drop k) x+(wt (p.drop k):ℝ)) := by
  induction k generalizing p with
  | zero => simp [cut,ev]
  | succ k ih =>
    cases p with
    | nil =>
      have he := ih []
      simp only [List.drop_nil,ev,wt,Int.cast_zero,add_zero,mul_zero] at he
      rw [cut,List.drop_nil,ev,wt]
      change 0 - ev (0 :: cut k []) x = _
      rw [ev,Int.cast_zero,show ev (cut k []) x=0 by linarith only [he]]
      simp
    | cons c p =>
      change ev (c::p) x-ev (c::cut k p) x=_
      rw [List.drop_succ_cons,ev,ev,pow_succ]
      linear_combination x*ih p

theorem sound {a d : ℤ} {k : ℕ} {p : P} (h : cert a d k p) {x : ℝ}
    (hx : |x| ≤ 1) (ha : (a:ℝ) ≤ d*x) : 0 ≤ ev p x := by
  let q := cut (2*k) p
  have ht : 0 ≤ ev q x := by
    rcases (abs_le.mp hx).2.eq_or_lt with hd|hd
    · subst x
      rw [show (1:ℝ)=(1:ℤ) by norm_num,atZ_ev]
      exact Int.cast_nonneg h.2.1
    let y := ((d:ℝ)*x-a)/(1-x)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd.le)
    have hp : 0 < (d:ℝ)+y := add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) hy
    have he : ((d:ℝ)+y)*x=a+y := by
      unfold y
      field_simp [ne_of_gt (sub_pos.mpr hd)]
      ring
    have hb := by_coeff (warp a d q).1 h.2.2 hy
    rw [(warped a d q he).1] at hb
    exact nonneg_of_mul_nonneg_right hb (pow_pos hp _)
  have hw := (abs_le.mp (bound (p.drop (2*k)) hx)).1
  have hp : 0 ≤ x^(2*k) := by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  have hv : 0 ≤ ev p x-ev q x := by rw [show q=cut (2*k) p from rfl,cut_eq];exact mul_nonneg hp (by linarith only [hw])
  linarith only [ht,hv]

end
end Whole77.Broad.Pos
