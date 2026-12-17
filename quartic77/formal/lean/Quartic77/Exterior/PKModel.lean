import Quartic77.Exterior.PKPanel
import Quartic77.Exterior.PKProbe
/- Adapted from Quartic75.Exterior PKArcData, PKModel, PKValidBase, PKValid, PKCollect. -/

/-! # Quartic77.Fixed.Dyadic model of a panel in the cubic coordinate -/
namespace PK77.Cert
open MidChord.Poly
open MidChord.Poly.Model hiding p
open Mid77.Check (one two sq hpoly)
open Mid77.Input (m a0 a1 a2 a3 a4 a5)
set_option autoImplicit false

structure ArcData where
  a : ℤ
  b : ℤ
  ji : ℤ
  jf : ℤ
  j : P
  v : P
  w : P
  prim : P

namespace ArcData
variable (s : ArcData)
def arg := Wide77.Check.affine (.dy s.a) (.dy s.b)
def jac := Wide77.Check.width (.dy s.a) (.dy s.b)
def three := two+one
def six := two*three
def gap (r0 u0 : ℤ) := literal r0 - literal u0
def roll := s.arg*(one-s.arg)
def level (r0 u0 : ℤ) := literal r0 - gap r0 u0*(sq s.arg*(three - two*s.arg))

def ode (r0 u0 : ℤ) :=
  s.level r0 u0 * exactP (diff s.j) + six*m*s.jac*gap r0 u0*s.roll*exactP s.j

def vres (r0 u0 : ℤ) :=
  let v := exactP s.v
  let q := Mid77.Input.q
  let p := Mid77.Input.p
  fast (exactP s.j) ((q-p)*sq s.roll*(fast v v) - q*(one-s.level r0 u0) + one) + tauM r0

def wres (r0 u0 : ℤ) :=
  let w := exactP s.w
  let q := Mid77.Input.q
  let p := Mid77.Input.p
  fast (exactP s.j) ((q-p)*(fast w w) - one + p - p*s.level r0 u0) - tauM r0

def terms (r0 u0 : ℤ) (sym : Bool) :=
  let z := s.level r0 u0
  let v := hpoly a3 a4 a5 z * (s.roll * exactP s.v)
  if sym then two*v else v + hpoly a0 a1 a2 z * exactP s.w

def density (r0 u0 : ℤ) (sym : Bool) :=
  sq (s.level r0 u0) * exactP (diff s.prim) -
    fast (six*s.jac*gap r0 u0*s.roll*exactP s.j) (s.terms r0 u0 sym)

end ArcData
end PK77.Cert

/-! # Analytic meaning of the integer residual checks -/
namespace PK77.Cert.ArcData
open MidChord.Poly MidChord.Poly.Model
open Mid77.Check (one_fit two_fit sq_fit hpoly_fit)
open Mid77.Input (q_fits p_fits m_fits a0_fits a1_fits a2_fits a3_fits a4_fits a5_fits)
open Quartic77.Fixed Quartic77.Fixed.Dyadic Panel
noncomputable section
set_option autoImplicit false
variable (s : ArcData) {t : ℝ} {r0 u0 : ℤ}
local notation "x₀" => X (val s.a) (val s.b) t
local notation "d₀" => d (val s.a) (val s.b)
local notation "l" => ell r0

private theorem fitArg (ht : |t| ≤ 1) : Fits t s.arg x₀ :=
  Wide77.Check.affine_fits (.dy s.a) (.dy s.b) ht

private theorem fitJac (ht : |t| ≤ 1) : Fits t s.jac d₀ :=
  Wide77.Check.width_fits (.dy s.a) (.dy s.b) ht

local notation "L" => PK77.b l
local notation "U" => val u0
local notation "z₀" => zz L U x₀
local notation "t₀" => PK77.t x₀

private theorem fitThree : Fits t three 3 := by
  rw [show (3:ℝ)=2+1 by norm_num]
  exact two_fit.add one_fit

private theorem fitSix (ht : |t| ≤ 1) : Fits t six 6 := by
  rw [show (6:ℝ)=2*3 by norm_num]
  exact two_fit.mul fitThree ht

private theorem fitRoll (ht : |t| ≤ 1) : Fits t s.roll t₀ :=
  (s.fitArg ht).mul (one_fit.sub (s.fitArg ht)) ht

private theorem fitGap (hp : 0 < tauR r0) : Fits t (gap r0 u0) (L-U) :=
  (b_fit hp).sub (literal_fits u0)

private theorem fitLevel (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.level r0 u0) z₀ := by
  have hu := s.fitArg ht
  exact (b_fit hp).sub ((fitGap hp).mul ((sq_fit hu ht).mul (fitThree.sub (two_fit.mul hu ht)) ht) ht)

theorem fitOde (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.ode r0 u0) (z₀*deriv (eval s.j) t + 6*Chart.m*d₀*(L-U)*t₀*eval s.j t) := by
  rw [(eval_der s.j t).deriv]
  have hf := (s.fitLevel (u0:=u0) hp ht).mul (exact_fits (diff s.j)) ht
  have hg := (((fitSix ht).mul m_fits ht).mul (s.fitJac ht) ht).mul (fitGap (u0:=u0) hp) ht
  exact hf.add ((hg.mul (s.fitRoll ht) ht).mul (exact_fits _) ht)

theorem fitV (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.vres r0 u0)
      (eval s.j t*(ChordForm.delta*t₀^2*(eval s.v t)^2 - (Data.q:ℝ)*(1-z₀)+1)+tau l) := by
  simp only [vres,fast_eq]
  have ha := sq_fit (s.fitRoll ht) ht
  have hu := ((q_fits.sub p_fits).mul ha ht).mul (sq_fit (exact_fits s.v) ht) ht
  have hv := q_fits.mul (one_fit.sub (s.fitLevel (u0:=u0) hp ht)) ht
  exact ((exact_fits s.j).mul ((hu.sub hv).add one_fit) ht).add (tauM_fit hp ht)

theorem fitW (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.wres r0 u0)
      (eval s.j t*(ChordForm.delta*(eval s.w t)^2 - 1 + (Data.p:ℝ) -
        (Data.p:ℝ)*z₀)-tau l) := by
  simp only [wres,fast_eq]
  have hu := (q_fits.sub p_fits).mul (sq_fit (exact_fits s.w) ht) ht
  have hw := ((hu.sub one_fit).add p_fits).sub (p_fits.mul (s.fitLevel (u0:=u0) hp ht) ht)
  exact ((exact_fits s.j).mul hw ht).sub (tauM_fit hp ht)

private theorem fitTerms (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.terms r0 u0 sym) (PK77.M sym z₀ (t₀*eval s.v t) (eval s.w t)) := by
  have hz := s.fitLevel (u0:=u0) hp ht
  have hv := (hpoly_fit ht a3_fits a4_fits a5_fits hz).mul ((s.fitRoll ht).mul (exact_fits s.v) ht) ht
  have hw := (hpoly_fit ht a0_fits a1_fits a2_fits hz).mul (exact_fits s.w) ht
  cases sym
  · exact hv.add hw
  · exact two_fit.mul hv ht

theorem fitDensity (sym : Bool) (hp : 0 < tauR r0) (ht : |t| ≤ 1) :
    Fits t (s.density r0 u0 sym)
      (z₀^2*eval (diff s.prim) t -
        6*d₀*(L-U)*t₀*eval s.j t*PK77.M sym z₀ (t₀*eval s.v t) (eval s.w t)) := by
  rw [density,fast_eq]
  have h := (((fitSix ht).mul (s.fitJac ht) ht).mul (fitGap (u0:=u0) hp) ht).mul (s.fitRoll ht) ht
  exact ((sq_fit (s.fitLevel hp ht) ht).mul (exact_fits _) ht).sub
    ((h.mul (exact_fits _) ht).mul (s.fitTerms sym hp ht) ht)

end
end PK77.Cert.ArcData

/-! # Integer residual inequalities for a panel at a fixed turn -/
namespace PK77.Cert
open MidChord.Poly
set_option autoImplicit false

/-- Lower bound for the scaled K coordinate at the turn, using the fit at zero. -/
def tauLower (r0 : ℤ) : ℤ := (tauM r0).p.headD 0 - (tauM r0).err

structure ArcData.Valid (s : ArcData) (r0 u0 : ℤ) (digits : ℕ) (sym : Bool) : Prop where
  le : s.a ≤ s.b
  vpos : wt s.v.tail ≤ s.v.headD 0
  wpos : wt s.w.tail ≤ s.w.headD 0
  ini : |atZ s.j (-1)-s.ji| * (10^digits*100000) ≤ 2*tauLower r0
  term : |atZ s.j 1-s.jf| * (10^digits*100000) ≤ 2*tauLower r0
  ode : (s.ode r0 u0).absSize * (10^digits*100000) ≤ tauLower r0
  v_res : (s.vres r0 u0).absSize * 10^digits ≤ S
  w_res : sym = false → (s.wres r0 u0).absSize * 10^digits ≤ S
  r_res : (s.density r0 u0 sym).absSize * 10^digits ≤ S

end PK77.Cert

/-! # Real arc panels certified by integer inequalities -/
namespace PK77.Cert
open PK77.Panel
open MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false

variable {r0 u0 : ℤ} {digits : ℕ} {t : ℝ}

private theorem ev_zero (p : P) : ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [ev]

theorem tauLower_le (hp : 0 < tauR r0) : (tauLower r0:ℝ) ≤ (S:ℝ)*tau (ell r0) := by
  have h := tauM_fit hp (show |(0:ℝ)| ≤ 1 by norm_num)
  unfold Fits at h
  rw [ev_zero] at h
  rw [tauLower,Int.cast_sub]
  linarith only [(abs_le.mp h).1]

private theorem error_of_size {v : ℝ} {e : ℤ}
    (hs : (S:ℝ)*|v| ≤ e) (he : e*10^digits ≤ S) : |v| ≤ 1/10^digits := by
  have hh : (e:ℝ)*10^digits ≤ S := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S:ℝ)*(1/10^digits) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

private theorem error_j {v c : ℝ} {e : ℤ}
    (hs : (S:ℝ)*|v| ≤ e) (he : (e:ℝ)*(10^digits*100000) ≤ c*((S:ℝ)*tau (ell r0))) :
    |v| ≤ c*jtol (ell r0) (1/10^digits) := by
  have hz : (e:ℝ) ≤ (S:ℝ)*(c*jtol (ell r0) (1/10^digits)) := by
    calc
      (e:ℝ) ≤ c*((S:ℝ)*tau (ell r0))/(10^digits*100000) :=
        (le_div_iff₀ (by positivity)).mpr he
      _ = _ := by unfold jtol; ring
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

private theorem marker {p : P} {z ji : ℤ} (hp : 0 < tauR r0)
    (he : |atZ p z-ji| * (10^digits*100000) ≤ 2*tauLower r0) :
    |eval p z-val ji| ≤ 2*jtol (ell r0) (1/10^digits) := by
  have h : (S:ℝ)*|eval p z-val ji| = ((|atZ p z-ji|:ℤ):ℝ) := by
    rw [eval,val,atZ_ev,← sub_div,abs_div,abs_of_pos Sp,mul_div_cancel₀ _ Sp.ne',
      Int.cast_abs,Int.cast_sub]
  have ho : ((|atZ p z-ji|:ℤ):ℝ)*(10^digits*100000) ≤ 2*(tauLower r0:ℝ) := by
    exact_mod_cast he
  exact error_j h.le (ho.trans (mul_le_mul_of_nonneg_left (tauLower_le hp) (by norm_num)))

variable {s : ArcData} {sym : Bool}

theorem ArcData.Valid.panel (p : s.Valid r0 u0 digits sym) (hp : 0 < tauR r0) :
    ArcPanel (ell r0) (val u0) (1/10^digits) sym (val s.a) (val s.b) (val s.ji) (val s.jf)
      (eval s.j) (eval s.v) (eval s.w) (eval (diff s.prim)) where
  le := div_le_div_of_nonneg_right (Int.cast_le.mpr p.le) Sp.le
  dj := fun t => (eval_der s.j t).differentiableAt
  cr := Model.continuous _
  ini := by simpa only [Int.cast_neg,Int.cast_one] using marker hp p.ini
  term := by simpa only [Int.cast_one] using marker hp p.term
  ode t ht := by
    have h := (s.fitOde (u0:=u0) hp (abs_le.mpr ht)).size (abs_le.mpr ht)
    have ho : ((s.ode r0 u0).absSize:ℝ)*(10^digits*100000) ≤ (tauLower r0:ℝ) := by
      exact_mod_cast p.ode
    have h' := error_j (r0:=r0) (digits:=digits) (c:=1) h (by
      rw [one_mul]
      exact ho.trans (tauLower_le hp))
    simpa only [one_mul] using h'
  res t ht := by
    have h := abs_le.mpr ht
    refine ⟨div_nonneg (ev_pos s.v p.vpos h) Sp.le,div_nonneg (ev_pos s.w p.wpos h) Sp.le,?_,?_,?_⟩
    · exact error_of_size ((s.fitV hp h).size h) p.v_res
    · exact fun he => error_of_size ((s.fitW hp h).size h) (p.w_res he)
    · exact error_of_size ((s.fitDensity sym hp h).size h) p.r_res

theorem ArcData.Valid.sum (p : s.Valid r0 u0 digits sym) (hp : 0 < tauR r0) :
    ASum (ell r0) (val u0) (1/10^digits) sym 1 (val s.a) (val s.b) (val s.ji) (val s.jf)
      (val (Wide77.Check.integral s.prim)) := by
  rw [← Wide77.Check.int_eq]
  exact .one (p.panel hp)


end
end PK77.Cert

/-! # Addition of adjoining panels with integer integrals -/
namespace PK77.Cert
open PK77.Panel
open MidChord.Poly MidChord.Poly.Model
open Wide77.Check (integral val_add)
noncomputable section
set_option autoImplicit false
variable {sym : Bool} {n m k : ℕ} {r₀ u₀ a b c ji jm jf i j : ℤ}

def Sum (r₀ u₀ : ℤ) (k : ℕ) (sym : Bool) (n : ℕ) (a b ji jf i : ℤ) :=
  ASum (ell r₀) (val u₀) (1/10^k) sym n (val a) (val b) (val ji) (val jf) (val i)

theorem ArcData.Valid.one {s : ArcData} (h : s.Valid r₀ u₀ k sym) (hp : 0 < tauR r₀)
    (he : integral s.prim = i) : Sum r₀ u₀ k sym 1 s.a s.b s.ji s.jf i := by
  rw [← he]
  exact h.sum hp

theorem join (u : Sum r₀ u₀ k sym n a b ji jm i) (v : Sum r₀ u₀ k sym m b c jm jf j) :
    Sum r₀ u₀ k sym (n+m) a c ji jf (i+j) := by
  unfold Sum
  rw [val_add]
  exact ASum.add u v

theorem Sum.replace {m : ℤ} (h : Sum r₀ u₀ k sym n a b ji jf i)
    (hm : i = m) : Sum r₀ u₀ k sym n a b ji jf m := hm ▸ h

theorem Sum.initial (h : Sum r₀ u₀ k true n 0 b S jf i) :
    ASum (ell r₀) (val u₀) (1/10^k) true n 0 (val b) 1 (val jf) (val i) := by
  unfold Sum at h
  have h1 : val S = 1 := div_self Sp.ne'
  have h0 : val 0 = 0 := by rw [val,Int.cast_zero,zero_div]
  simpa only [h0,h1] using h

end
end PK77.Cert
