import Quartic75.Medium.MCResidual

/-! # From integer checks to a real chord approximation -/
namespace MidChord.Check
open Poly Poly.Model
set_option autoImplicit false

/-- Each check uses integer arithmetic. The two wall discrepancies
use endpoint evaluation. The remaining residuals use the sum of
absolute coefficient values plus the model error. -/
structure Valid (s : Sample) : Prop where
  k : wt s.k ≤ 2*S
  u : wt s.u ≤ 2*S
  w : wt s.w ≤ 2*S
  r : wt s.r ≤ 10^12*S
  upos : wt s.u.tail ≤ s.u.headD 0
  wneg : wt s.w.tail ≤ -(s.w.headD 0)
  ini : s.wall.atSize 1 * 10^240 ≤ S
  term : s.wall.atSize (-1) * 10^240 ≤ S
  ode : s.ode.absSize * 10^240 ≤ S
  usq : s.squareU.absSize * 10^240 ≤ S
  wsq : s.squareW.absSize * 10^240 ≤ S
  r_res : s.density.absSize * 10^240 ≤ S

noncomputable section
variable {s : Sample} {t : ℝ}

private theorem weight {p : P} {n : ℤ} (hp : wt p ≤ n*S) (ht : |t| ≤ 1) :
    |eval p t| ≤ (n:ℝ) := by
  have hw : (wt p:ℝ) ≤ (n:ℝ)*S := by exact_mod_cast hp
  rw [eval, abs_div, abs_of_pos Sp, div_le_iff₀ Sp]
  exact (Poly.bound p ht).trans hw

private theorem ev_neg (p : P) (hp : wt p.tail ≤ -(p.headD 0)) (ht : |t| ≤ 1) :
    ev p t ≤ 0 := by
  cases p with
  | nil => simp [ev]
  | cons c p =>
    change wt p ≤ -c at hp
    have hc : (wt p:ℝ) ≤ -(c:ℝ) := by exact_mod_cast hp
    have he : |t*ev p t| ≤ -(c:ℝ) := by
      rw [abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (Poly.bound p ht)).trans hc
    rw [ev]
    linarith only [(abs_le.mp he).2]

private theorem error_of_size {v : ℝ} {e : ℤ} (hs : (S:ℝ)*|v| ≤ e)
    (he : e * 10^240 ≤ S) : |v| ≤ tol := by
  have hh : (e:ℝ)*10^240 ≤ S := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S:ℝ)*tol := by
    rw [tol, mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

private theorem wall_error (s : Sample) (z : ℤ) (hz : |(z:ℝ)| ≤ 1)
    (he : s.wall.atSize z * 10^240 ≤ S) :
    |eval s.k z - K (X (val s.l) (val s.b) z)| ≤ tol :=
  error_of_size (s.fitWall hz).sizeAt he

/-- Domain membership is checked separately from the polynomial
and rounding computations. -/
theorem Valid.approx (hv : Valid s) (hl : val s.l ∈ left) (hb : val s.b ∈ right) :
    Approx (val s.l) (val s.b) (eval s.k) (eval s.u) (eval s.w) (eval s.r) where
  ha := hl
  hb := hb
  dk := fun t => (eval_der s.k t).differentiableAt
  cr := Model.continuous s.r
  ini := by simpa only [Int.cast_one, X_right] using wall_error s 1 (by norm_num) hv.ini
  term := by
    simpa only [Int.cast_neg, Int.cast_one, X_left] using wall_error s (-1) (by norm_num) hv.term
  k_bound t ht := by simpa only [Int.cast_ofNat] using weight hv.k (abs_le.mpr ht)
  u_bound t ht := by simpa only [Int.cast_ofNat] using weight hv.u (abs_le.mpr ht)
  w_bound t ht := by simpa only [Int.cast_ofNat] using weight hv.w (abs_le.mpr ht)
  r_bound t ht := by simpa only [Int.cast_pow, Int.cast_ofNat] using weight hv.r (abs_le.mpr ht)
  u_pos t ht := div_nonneg (ev_pos s.u hv.upos (abs_le.mpr ht)) Sp.le
  w_neg t ht := div_nonpos_of_nonpos_of_nonneg (ev_neg s.w hv.wneg (abs_le.mpr ht)) Sp.le
  ode t ht := error_of_size ((s.fitOde (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.ode
  u_res t ht := error_of_size ((s.fitU (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.usq
  w_res t ht := error_of_size ((s.fitW (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.wsq
  r_res t ht := error_of_size ((s.fitDensity (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.r_res

#print axioms Valid.approx

end
end MidChord.Check
