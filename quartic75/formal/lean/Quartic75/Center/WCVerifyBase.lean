import Quartic75.Center.WCResidual
import Quartic75.Medium.MCVerifyBase

/-! # From integer residual checks to verified real panels -/
namespace WideChord.Check
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false

/-- For point markers the fit is valid at zero. Only the constant term
    and the accumulated error are needed to order the endpoints. -/
def lead (l r : Pt) : ℤ :=
  let a := r.model-l.model
  a.p.headD 0 - a.err

structure WallValid (s : WallData) : Prop where
  le : 0 ≤ lead s.l s.r
  r_res : s.density.absSize * 10^150 ≤ S

structure ArcValid (s : ArcData) : Prop where
  le : 0 ≤ lead s.l s.r
  upos : wt s.u.tail ≤ s.u.headD 0
  wneg : wt s.w.tail ≤ -(s.w.headD 0)
  ini : s.ini.atSize (-1) * 10^150 ≤ S
  term : s.term.atSize 1 * 10^150 ≤ S
  ode : s.ode.absSize * 10^150 ≤ S
  usq : s.squareU.absSize * 10^150 ≤ S
  wsq : s.squareW.absSize * 10^150 ≤ S
  r_res : s.density.absSize * 10^150 ≤ S

noncomputable section
variable {t : ℝ}

private theorem ev_zero (p : P) : ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [ev]

theorem ordered {l r : Pt} (h : 0 ≤ lead l r) : l.value ≤ r.value := by
  let a := r.model-l.model
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have ha : Fits 0 a (r.value-l.value) := (r.fits ht).sub (l.fits ht)
  unfold Fits at ha
  rw [ev_zero] at ha
  have hh : a.err ≤ a.p.headD 0 := sub_nonneg.mp h
  have hr : (a.err:ℝ) ≤ (a.p.headD 0:ℤ) := Int.cast_le.mpr hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ Sp
  linarith only [(abs_le.mp ha).1,hr]

private theorem ev_neg (p : P) (hp : wt p.tail ≤ -(p.headD 0)) (ht : |t| ≤ 1) :
    ev p t ≤ 0 := by
  cases p with
  | nil => simp [ev]
  | cons c p =>
    change wt p ≤ -c at hp
    have hc : (wt p:ℝ) ≤ -(c:ℝ) := by exact_mod_cast hp
    have he : |t*ev p t| ≤ -(c:ℝ) := by
      rw [abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (MidChord.Poly.bound p ht)).trans hc
    rw [ev]
    linarith only [(abs_le.mp he).2]

private theorem error_of_size {v : ℝ} {e : ℤ} (hs : (S:ℝ)*|v| ≤ e)
    (he : e * 10^150 ≤ S) : |v| ≤ tol := by
  have hh : (e:ℝ)*10^150 ≤ S := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S:ℝ)*tol := by
    rw [tol, mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

theorem WallValid.panel {s : WallData} (hv : WallValid s) :
    WallPanel s.l.value s.r.value (eval (diff s.prim)) where
  le := ordered hv.le
  cr := Model.continuous _
  r_res t ht := error_of_size ((s.fitDensity (t := t) (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.r_res

theorem ArcValid.panel {s : ArcData} (hv : ArcValid s) :
    ArcPanel s.l.value s.r.value s.ki.value s.kf.value
      (eval s.k) (eval s.u) (eval s.w) (eval (diff s.prim)) where
  le := ordered hv.le
  dk := fun t => (eval_der s.k t).differentiableAt
  cr := Model.continuous _
  u_pos t ht := div_nonneg (ev_pos s.u hv.upos (t := t) (abs_le.mpr ht)) Sp.le
  w_neg t ht := div_nonpos_of_nonpos_of_nonneg (ev_neg s.w hv.wneg (t := t) (abs_le.mpr ht)) Sp.le
  ini := by
    have hp := s.fitIni (t := ((-1:ℤ):ℝ)) (by norm_num)
    simpa only [Int.cast_neg,Int.cast_one] using error_of_size hp.sizeAt hv.ini
  term := by
    have hp := s.fitTerm (t := ((1:ℤ):ℝ)) (by norm_num)
    simpa only [Int.cast_one] using error_of_size hp.sizeAt hv.term
  ode t ht := error_of_size ((s.fitOde (t := t) (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.ode
  u_res t ht := error_of_size ((s.fitU (t := t) (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.usq
  w_res t ht := error_of_size ((s.fitW (t := t) (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.wsq
  r_res t ht := error_of_size ((s.fitDensity (t := t) (abs_le.mpr ht)).size (abs_le.mpr ht)) hv.r_res

theorem WallValid.sum {s : WallData} (hv : WallValid s) :
    WSum 1 s.l.value s.r.value (val (integral s.prim)) := by
  rw [← int_eq]
  exact .one hv.panel

theorem ArcValid.sum {s : ArcData} (hv : ArcValid s) :
    ASum 1 s.l.value s.r.value s.ki.value s.kf.value (val (integral s.prim)) := by
  rw [← int_eq]
  exact .one hv.panel

#print axioms WallValid.panel
#print axioms ArcValid.panel
#print axioms WallValid.sum
#print axioms ArcValid.sum

end
end WideChord.Check
